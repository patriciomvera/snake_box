import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6443073552) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 14227767372) (lf 101716168335525) (lf 101716168335525)) (node (lf 1827037) (lf 1044953870336065550) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 11342520453) (lf 1134992876326453276) (lf 11342520453) (lf 11342520453)) (node (lf 16308936883) (lf 882790748645785614) (lf 16308936883) (lf 16308936883)) (node (lf 7315693605) (lf 1153055660595642472) (lf 7315693605) (lf 7315693605)) (lf 107212852920336)) (node (node (lf 117110136283269) (lf 95668786282536) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 1071947981182058534) (lf 516157) (lf 516157)) (lf 1958125) (lf 810742501865848876)) (node (node (lf 1581215) (lf 98967723868206) (lf 1581215) (lf 1581215)) (node (lf 1026937276495052932) (lf 1071986464089030764) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1139548161054703836) (lf 864776894657298448))) (node (node (node (lf 1089541) (lf 7822131141761518780444) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 1130485978969063432) (lf 11611234443) (lf 11611234443)) (node (lf 6510321749) (lf 1044953871812460580) (lf 6510321749) (lf 6510321749)) (lf 3391829)) (node (node (lf 42334217805837) (lf 6420241643651337650206) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 137998641971220) (lf 134702591025317) (lf 134702591025317)) (lf 7047274567) (lf 10939367440)) (node (node (lf 118208171532435) (lf 11274879016) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004372394033306) (lf 1130538758749208632) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 8389566549) (lf 1135002774548742190)) (node (node (lf 88255274414894044026257412) (lf 117659421818926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663119) (lf 6124994647185017716744) (lf 1663119) (lf 1663119)) (lf 3227913) (lf 1134993975837704208))) (node (node (node (lf 11074117765) (lf 7084324429206577840156) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1071941932593037320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510338079) (lf 1044953873154637880) (lf 6510338079) (lf 6510338079)) (lf 3162467)) (node (node (lf 96217938911371) (lf 100066161770526) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 1044920335768289302) (lf 135802102669479) (lf 135802102669479)) (lf 7047028777) (lf 878296495806578716)) (node (node (lf 1515657) (lf 810742495758942252) (lf 1515657) (lf 1515657)) (node (lf 4228243487) (lf 140754334285892) (lf 4228243487) (lf 4228243487)) (lf 1135041811574325428) (lf 105559559266368)) (node (node (lf 96218610196615) (lf 117659824472116) (lf 96218610196615) (lf 96218610196615)) (node (lf 12544308438262509764628) (lf 140746615734280) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3440925) (lf 954857684640038928))) (node (node (node (lf 4765048839) (lf 9297969746852769595420) (lf 4765048839) (lf 4765048839)) (node (lf 4362461229) (lf 1130511268005314572) (lf 4362461229) (lf 4362461229)) (node (lf 1876163) (lf 1153052359644790852) (lf 1876163) (lf 1876163)) (lf 3342703)) (node (node (lf 46731190509587) (lf 6641602578033813061672) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542185) (lf 1130533259848810532) (lf 35737953542185) (lf 35737953542185)) (lf 15906676909) (lf 1135014319085289502)) (node (node (lf 10478164998020038606868) (lf 9298023798844391161900) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 138004280311912) (lf 614467) (lf 614467)) (lf 206716105719864) (lf 116561319559252)) (node (node (lf 3825541159) (lf 12885491776) (lf 3825541159) (lf 3825541159)) (node (lf 12618104422856248672278) (lf 9076626823570268815372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260711) (lf 12080021520)))) (node (node (node (node (lf 1138821) (lf 1135023662652096528) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 1135023662652194900) (lf 128105521160359) (lf 128105521160359)) (node (lf 1810587) (lf 118757188485140) (lf 1810587) (lf 1810587)) (lf 3195205)) (node (node (lf 11476770955) (lf 963856088607408156) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 1044920335231418382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906709733) (lf 1153056760375722092) (lf 15906709733) (lf 15906709733)) (lf 94560953065488)) (node (node (lf 47832447049751) (lf 9297969753449839362088) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 882806692436803640) (lf 516123) (lf 516123)) (lf 17248919785) (lf 94568939356204)) (node (node (lf 319523) (lf 100067235512366) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1130538762238869612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3187075) (lf 1134992876326060048))) (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 828747552714588168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241820749) (lf 972878685722312742) (lf 6241820749) (lf 6241820749)) (lf 3424599)) (node (node (lf 774704907278172292) (lf 774706002426953758) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319140) (lf 1130531059751780372) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7449927719) (lf 6442999824)) (node (node (lf 1237141) (lf 954855486422417448) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 118760409694235) (lf 8389140541) (lf 8389140541)) (lf 139104664576213) (lf 819754099167117364)) (node (node (lf 99517145063557) (lf 100067638165556) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839167571) (lf 747672309632122888) (lf 5839167571) (lf 5839167571)) (lf 3244301) (lf 819747494782369808))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1107970729612066824) (lf 7449468967) (lf 7449468967)) (node (lf 1826975) (lf 1153049060304551992) (lf 1826975) (lf 1826975)) (lf 3309929)) (node (node (lf 11745222791) (lf 9298023791147809767454) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 140754333909014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 128108541542568) (lf 107212853280796)) (node (node (lf 972878684649324680) (lf 9297969755648862617644) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819292335) (lf 138004279394374) (lf 12819292335) (lf 12819292335)) (lf 135805189939383) (lf 13087801408)) (node (node (lf 100617059360903) (lf 7822284278442500816950) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311307415701) (lf 9003056017858387312648) (lf 119311307415701) (lf 119311307415701)) (lf 3359007) (lf 819750793317302288))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (node (lf 4362461201) (lf 1044920335097200652) (lf 4362461201) (lf 4362461201)) (node (lf 1892547) (lf 135254426697798) (lf 1892547) (lf 1892547)) (lf 3449251)) (node (node (lf 10182981059645083369476) (lf 774711499985092648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511056563710617616424) (lf 140748495478820) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1957999) (lf 878296496611885096)) (node (node (lf 990878240020267148) (lf 963864884029259820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 138005085618292) (lf 1728707) (lf 1728707)) (lf 2056435) (lf 1335392)) (node (node (lf 57728185999399) (lf 1135012667535753280) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798002144061571222) (lf 118756651614220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211569) (lf 100062001020944)))) (node (node (node (node (lf 1138823) (lf 786448) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 138552827412566) (lf 128104447385737) (lf 128104447385737)) (node (lf 1826971) (lf 972878684648570902) (lf 1826971) (lf 1826971)) (lf 3211591)) (node (node (lf 1155085) (lf 6346436652957855711262) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1130534357884059662) (lf 64325255864341) (lf 64325255864341)) (lf 16443613413) (lf 98966985670672)) (node (node (lf 12282159251) (lf 7896026211044618059816) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 138003206307896) (lf 1564843) (lf 1564843)) (lf 140753462198504) (lf 11544059948)) (node (node (lf 1368227) (lf 105564793733166) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 140754334679156) (lf 57729259970569) (lf 57729259970569)) (lf 3260675) (lf 783713199668314128))) (node (node (node (lf 2483200005) (lf 6715371533333206204444) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 85221278531592) (lf 7315234853) (lf 7315234853)) (node (lf 6241755165) (lf 1153029267886997542) (lf 6241755165) (lf 6241755165)) (lf 3318163)) (node (node (lf 774704907278172292) (lf 94568603549726) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 140754333892628) (lf 1499191) (lf 1499191)) (lf 16040927463) (lf 138551552344080)) (node (node (lf 1777815) (lf 11275075624) (lf 1777815) (lf 1777815)) (node (lf 4094009373) (lf 1044942876092203076) (lf 4094009373) (lf 4094009373)) (lf 139104664461493) (lf 107214464090164)) (node (node (lf 8412526040113757855906) (lf 105565196386356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16309215443) (lf 7231952413996934955016) (lf 16309215443) (lf 16309215443)) (lf 3457297) (lf 92365419511824))) (node (node (node (lf 1543577607) (lf 783712101901647900) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 698136016963354636) (lf 131403384938639) (lf 131403384938639)) (node (lf 193520556818524) (lf 118760409710660) (lf 193520556818524) (lf 193520556818524)) (lf 3244397)) (node (node (lf 1140973581) (lf 1134993975838081054) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 882795697320525860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040943787) (lf 1135014318951071772)) (node (node (lf 1286299) (lf 819749696624312364) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 138004682096710) (lf 1581121) (lf 1581121)) (lf 1112522164304265398) (lf 1597512)) (node (node (lf 8486322024707362447522) (lf 12214403126) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8117540287063797563540) (lf 972855594232954892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195173) (lf 95663954444304))) (node (node (node (lf 40134926016521) (lf 864776896805077020) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362412049) (lf 1071941932861472780) (lf 4362412049) (lf 4362412049)) (node (lf 1990819) (lf 1062977069904658536) (lf 1990819) (lf 1990819)) (lf 3375485)) (node (node (lf 10537312389) (lf 94569274638376) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719529) (lf 1130511269750145062) (lf 106115288719529) (lf 106115288719529)) (lf 201218077802542) (lf 1134999476013858856)) (node (node (lf 10551960965571011592206) (lf 116559775957036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 1130533264412213352) (lf 46734412128261) (lf 46734412128261)) (lf 14020088513050675216444) (lf 16912449603)) (node (node (lf 7046766629) (lf 116561118134336) (lf 7046766629) (lf 7046766629)) (node (lf 14564384981) (lf 140751985016844) (lf 14564384981) (lf 14564384981)) (lf 3424567) (lf 105558217064464)))) (node (node (node (node (lf 1204363) (lf 6641539521041959993372) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 698136016694919176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 2056395) (lf 1153012775078117412) (lf 2056395) (lf 2056395)) (lf 3162443)) (node (node (lf 24740957921293) (lf 756691603649003550) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 1130494775867523092) (lf 134702591025331) (lf 134702591025331)) (lf 16443547813) (lf 105564055535632)) (node (node (lf 14429708439) (lf 864783492264230952) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 1071957876786708536) (lf 1466523) (lf 1466523)) (lf 16443662515) (lf 95668450983982)) (node (node (lf 29140078370853) (lf 11677564974) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663115) (lf 1152998479547695112) (lf 1663115) (lf 1663115)) (lf 3547567) (lf 86866250678288))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1044920334828765192) (lf 130303739076749) (lf 130303739076749)) (node (lf 16980353181) (lf 1153049059096592422) (lf 16980353181) (lf 16980353181)) (lf 3473761)) (node (node (lf 25840603750411) (lf 810734799445983262) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 1130511268676403222) (lf 65424633159703) (lf 65424633159703)) (lf 16040911015) (lf 1597456)) (node (node (lf 1515669) (lf 783720898263105580) (lf 1515669) (lf 1515669)) (node (lf 4362592311) (lf 1071964473856475204) (lf 4362592311) (lf 4362592311)) (lf 1135041812513980596) (lf 12214255651)) (node (node (lf 1368103) (lf 7896161325630509187124) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879364) (lf 1153022668803866632) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3162391) (lf 810742494416699408))) (node (node (node (lf 2617368583) (lf 783712103512260636) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664260750) (lf 747682759690207244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 843811) (lf 1071975471724216388) (lf 843811) (lf 843811)) (lf 3211631)) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 138003206144036) (lf 3825655861) (lf 3825655861)) (lf 13429720636300764741676) (lf 819744752982736926)) (node (node (lf 1286173) (lf 864785691555921964) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 138005219033158) (lf 17248559289) (lf 17248559289)) (lf 7986815033) (lf 138551552344140)) (node (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (node (lf 9003002018649834291348) (lf 1153011673955860492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326245) (lf 98960878764048))) (node (node (node (lf 9740205152082650513412) (lf 1134992876326420508) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 738675560569667598) (lf 1466419) (lf 1466419)) (node (lf 7852597349) (lf 140753327816812) (lf 7852597349) (lf 7852597349)) (lf 3506557)) (node (node (lf 14295670933) (lf 783718698971414568) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 138003206160422) (lf 12953526453) (lf 12953526453)) (lf 16040911023) (lf 11274838056)) (node (node (lf 12819095695) (lf 138550008840236) (lf 12819095695) (lf 12819095695)) (node (lf 125358554259650) (lf 1130537662458789992) (lf 125358554259650) (lf 125358554259650)) (lf 141304224719069) (lf 774704900767711248)) (node (node (lf 3825541129) (lf 12885688384) (lf 3825541129) (lf 3825541129)) (node (lf 778323) (lf 972859992413749262) (lf 778323) (lf 778323)) (lf 3391803) (lf 1135012667535654928))))) (node (node (node (node (node (lf 90119) (lf 138546787221520) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 14362001484) (lf 92919941079177) (lf 92919941079177)) (node (lf 1810643) (lf 140751985033230) (lf 1810643) (lf 1810643)) (lf 3522881)) (node (node (lf 92368171745412) (lf 10469605404) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282388627) (lf 85221681184782) (lf 12282388627) (lf 12282388627)) (node (lf 7852564549) (lf 1153056760107286632) (lf 7852564549) (lf 7852564549)) (lf 86863767650320)) (node (node (lf 1237015) (lf 810740296735686696) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 1130534359494672422) (lf 499763) (lf 499763)) (lf 17248936169) (lf 819749701120606252)) (node (node (lf 1581213) (lf 819750794793762862) (lf 1581213) (lf 1581213)) (node (lf 12027664485213765386246) (lf 1130534364192292972) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 17249050817) (lf 85766739034128))) (node (node (node (lf 872488965) (lf 7895918118056491204636) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 738675560167014408) (lf 15772000427) (lf 15772000427)) (node (lf 6510321741) (lf 140751985213476) (lf 6510321741) (lf 6510321741)) (lf 3424597)) (node (node (lf 81000834017446539126980612) (lf 6641602572536254922782) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025301) (lf 118757658886164) (lf 134702591025301) (lf 134702591025301)) (lf 7047274535) (lf 13086851088)) (node (node (lf 118208171532423) (lf 954855485617045544) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 140754334187576) (lf 4362575925) (lf 4362575925)) (lf 8389566517) (lf 11678277678)) (node (node (lf 99517413531813) (lf 11677728814) (lf 99517413531813) (lf 99517413531813)) (node (lf 1826959) (lf 675614715594063880) (lf 1826959) (lf 1826959)) (lf 3293449) (lf 10603446288))) (node (node (node (lf 13221601413) (lf 774704902915325980) (lf 13221601413) (lf 13221601413)) (node (lf 129753983254668) (lf 1130534357481406472) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376054815) (lf 1071975470918910008) (lf 6376054815) (lf 6376054815)) (lf 3178857)) (node (node (lf 10671480971) (lf 864777994974527518) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669463) (lf 1130531059885998102) (lf 135802102669463) (lf 135802102669463)) (lf 13282128667113555558440) (lf 783712100156727324)) (node (node (lf 1777801) (lf 810742496027377708) (lf 1777801) (lf 1777801)) (node (lf 12953575607) (lf 14496784454) (lf 12953575607) (lf 12953575607)) (lf 2023543) (lf 107215269396544)) (node (node (lf 127005338443943) (lf 1135006070466150452) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704738771155) (lf 1044953869933412360) (lf 134704738771155) (lf 134704738771155)) (lf 3473693) (lf 94564442800144))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (node (lf 3154485265) (lf 85221546967052) (lf 3154485265) (lf 3154485265)) (node (lf 1876131) (lf 127557845188678) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 46732801187861) (lf 6715389554328785485864) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 1071946881670430756) (lf 4362543157) (lf 4362543157)) (lf 16980484269) (lf 10940039198)) (node (node (lf 10478164998020038606860) (lf 105564659515436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 129756868862060) (lf 680003) (lf 680003)) (lf 206715971502136) (lf 14362001475)) (node (node (lf 2751782921) (lf 954868679756578880) (lf 2751782921) (lf 2751782921)) (node (lf 135804250415255) (lf 1153022669072302092) (lf 135804250415255) (lf 135804250415255)) (lf 3309863) (lf 864791188308672528)))) (node (node (node (node (lf 1204357) (lf 14227767312) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 14227865684) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827027) (lf 140751985082388) (lf 1827027) (lf 1827027)) (lf 3227973)) (node (node (lf 13624254603) (lf 117658213859356) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1130531059349127182) (lf 1482805) (lf 1482805)) (node (lf 16443580645) (lf 1153056760912593012) (lf 16443580645) (lf 16443580645)) (lf 94568939094032)) (node (node (lf 10256777031044682629126) (lf 98967321215016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1007679) (lf 1130511270958104632) (lf 1007679) (lf 1007679)) (lf 1941737) (lf 107213927055404)) (node (node (lf 352291) (lf 864786790799114286) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 140754334613612) (lf 57729259987013) (lf 57729259987013)) (lf 3195139) (lf 10469212176))) (node (node (node (lf 1409392645) (lf 6346436651858344083484) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1130504670667014152) (lf 1417261) (lf 1417261)) (node (lf 8389369941) (lf 8560118003799113007142) (lf 8389369941) (lf 8389369941)) (lf 3359067)) (node (node (lf 85771370446980) (lf 7822194193255813709854) (lf 85771370446980) (lf 85771370446980)) (node (lf 1098979476296319124) (lf 1062934734143586324) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7986798663) (lf 13087014928)) (node (node (lf 14563860629) (lf 116559507521576) (lf 14563860629) (lf 14563860629)) (node (lf 4094074925) (lf 118760410406980) (lf 4094074925) (lf 4094074925)) (lf 139104664576181) (lf 107214463893556)) (node (node (lf 125906229469349) (lf 7822284277342989189172) (lf 125906229469349) (lf 125906229469349)) (node (lf 5704933395) (lf 972868788104249352) (lf 5704933395) (lf 5704933395)) (lf 3162383) (lf 864783491727163408))) (node (node (node (lf 7231862348606289805445) (lf 6641611578635998052380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468943) (lf 1130538755527983112) (lf 7449468943) (lf 7449468943)) (node (lf 193520556818524) (lf 9076861034940148318264) (lf 193520556818524) (lf 193520556818524)) (lf 3342697)) (node (node (lf 11745353871) (lf 105563719991326) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 747687708499165220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449976939) (lf 107212853313564)) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 129752774836294) (lf 12819292319) (lf 12819292319)) (lf 135805928259798) (lf 13086851144)) (node (node (lf 127005875364007) (lf 864791190456238134) (lf 127005875364007) (lf 127005875364007)) (node (lf 134704738771093) (lf 9076842994153359736840) (lf 134704738771093) (lf 134704738771093)) (lf 3408159) (lf 864786790262095888))) (node (node (node (lf 11208351879) (lf 864776895462899740) (lf 11208351879) (lf 11208351879)) (node (lf 4362444841) (lf 1130531059214909452) (lf 4362444841) (lf 4362444841)) (node (lf 1990891) (lf 17181638726) (lf 1990891) (lf 1990891)) (lf 3539321)) (node (node (lf 10537312403) (lf 7822194198753371848744) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719541) (lf 140754334023716) (lf 106115288719541) (lf 106115288719541)) (lf 201218077835366) (lf 92369916067880)) (node (node (lf 1302559) (lf 94564443062316) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 138005219836022) (lf 1613893) (lf 1613893)) (lf 2056427) (lf 786499)) (node (node (lf 57727112241161) (lf 12885524544) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108004270019068054) (lf 1044953870201847820) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244337) (lf 1135007169977434128)))) (node (node (node (node (lf 1204359) (lf 16912449552) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 16912449632) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728715) (lf 118757322702870) (lf 1728715) (lf 1728715)) (lf 3227975)) (node (node (lf 15944059559947) (lf 6641584558137745408030) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987297813) (lf 1130537656418992142) (lf 64324987297813) (lf 64324987297813)) (lf 15906676933) (lf 107214463729680)) (node (node (lf 14429642899) (lf 819747497601056808) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 1044936279022436408) (lf 1564827) (lf 1564827)) (lf 1990771) (lf 13087637548)) (node (node (lf 1400995) (lf 11677532206) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 140754334695542) (lf 1663051) (lf 1663051)) (lf 3350935) (lf 810734797835190288))) (node (node (node (lf 4630683653) (lf 7084306414808068325404) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 137997836664840) (lf 7315234829) (lf 7315234829)) (node (lf 8389369885) (lf 118758396444710) (lf 8389369885) (lf 8389369885)) (lf 3375457)) (node (node (lf 94568470126724) (lf 7084333437505344225310) (lf 94568470126724) (lf 94568470126724)) (node (lf 31339772698647) (lf 738675561106538518) (lf 31339772698647) (lf 31339772698647)) (lf 16577798375) (lf 286736)) (node (node (lf 14563860617) (lf 138549740404776) (lf 14563860617) (lf 14563860617)) (node (lf 8389107757) (lf 1130531062973005892) (lf 8389107757) (lf 8389107757)) (lf 139104664330421) (lf 1135006073083625524)) (node (node (lf 8412490009117514285188) (lf 963869282075770932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134419) (lf 828737102924939272) (lf 14430134419) (lf 14430134419)) (lf 3178773) (lf 1134999473395925008))) (node (node (node (lf 2617319431) (lf 783712102170083356) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 698139315498287116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 23623114846) (lf 140750642266180) (lf 23623114846) (lf 23623114846)) (lf 3309933)) (node (node (lf 1140973577) (lf 10603823134) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 90170355925028) (lf 1515577) (lf 1515577)) (lf 9224444023324234301610) (lf 10469531676)) (node (node (lf 1302683) (lf 9297978762848117375020) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 134150821412934) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 135805122822326) (lf 116561319460940)) (node (node (lf 8486285992611741450374) (lf 963870381587398710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9003002018649834406036) (lf 1152999579327774732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227941) (lf 1135002771930857488))) (node (node (node (lf 9740061023700435124228) (lf 9298023790048298139676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1369129474180087848) (lf 1098963530625744908) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8929278100447367282850) (lf 1071984269159415912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391869)) (node (node (lf 12147990677) (lf 6641611585233067819048) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 91269867552806) (lf 12953526455) (lf 12953526455)) (lf 1958123) (lf 1135014319756378152)) (node (node (lf 10551960982613777399830) (lf 963864884700430380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 1071984265065775208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 14020088513050138345532) (lf 16913031292)) (node (node (lf 31338833158153) (lf 963875879816708160) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564376788) (lf 9076842996352382992396) (lf 14564376788) (lf 14564376788)) (lf 3211577) (lf 954868679756480528)))) (node (node (node (node (lf 1335435) (lf 6715326497336932417564) (lf 1335435) (lf 1335435)) (node (lf 1044936279962452104) (lf 698139315229851656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663131) (lf 1153022670682914852) (lf 1663131) (lf 1663131)) (lf 3391821)) (node (node (lf 42333143965709) (lf 756691603917439006) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 828747553519894548) (lf 99517816152213) (lf 99517816152213)) (lf 15369543845) (lf 4832124944)) (node (node (lf 12282159239) (lf 7822284270745919422504) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 1130534360702631992) (lf 2056371) (lf 2056371)) (lf 16309182643) (lf 107214061273134)) (node (node (lf 88253503491431971867082756) (lf 954858784957300782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928551661581) (lf 972855593964519432) (lf 59928551661581) (lf 59928551661581)) (lf 3383707) (lf 86866519113744))) (node (node (node (lf 11074084997) (lf 6420241642551826022428) (lf 11074084997) (lf 11074084997)) (node (lf 95119165653132) (lf 1130531058946473992) (lf 95119165653132) (lf 95119165653132)) (node (lf 138553297895580) (lf 9076861025044543668262) (lf 138553297895580) (lf 138553297895580)) (lf 3490145)) (node (node (lf 9961448974183116652550) (lf 810734800788160542) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 85222218055702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781927) (lf 878288799225069596)) (node (node (lf 1777813) (lf 7895990184446622285868) (lf 1777813) (lf 1777813)) (node (lf 4362592303) (lf 1130537660042870852) (lf 4362592303) (lf 4362592303)) (lf 1135041812513849524) (lf 12214362166)) (node (node (lf 88859811084653856798556166) (lf 954862083492184116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544200348022960848916) (lf 972885280778911752) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3211543) (lf 819749693805658128))) (node (node (node (lf 4764852231) (lf 9297942725255005323292) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 828747552983023628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106994141370981130044981282) (lf 140751985475652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244399)) (node (node (lf 14161207443) (lf 10603986974) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 1044925283906158628) (lf 35737953558569) (lf 35737953558569)) (lf 16980484331) (lf 864777994370547742)) (node (node (lf 33537050976269) (lf 7822284272944942678060) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750441922744) (lf 17181139014) (lf 140750441922744) (lf 140750441922744)) (lf 7852597305) (lf 1335372)) (node (node (lf 2751782949) (lf 12214599734) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 972868788372684812) (lf 1761367) (lf 1761367)) (lf 3162407) (lf 98961147199504))) (node (node (node (lf 9740205152083120300038) (lf 954848888547278876) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 747682759824424974) (lf 3691421747) (lf 3691421747)) (node (lf 7047258181) (lf 140753462034542) (lf 7047258181) (lf 7047258181)) (lf 3539325)) (node (node (lf 99516339626117) (lf 7895990182247599030312) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622761) (lf 1044926383417786406) (lf 12416622761) (lf 12416622761)) (lf 1958063) (lf 13087604776)) (node (node (lf 8191210140077751713934) (lf 6715425586424339398702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 116561454579844) (lf 1108013062084804712) (lf 116561454579844) (lf 116561454579844)) (lf 1153060609606975724) (lf 783712100156669968)) (node (node (lf 7046897705) (lf 138551351017536) (lf 7046897705) (lf 7046897705)) (node (lf 778315) (lf 972878684111699982) (lf 778315) (lf 778315)) (lf 3350935) (lf 12885426192))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 622608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 786508) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810635) (lf 9076861011850404134926) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 1006739467) (lf 9298113862040845713436) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 137998239318030) (lf 16308953267) (lf 16308953267)) (node (lf 7852564517) (lf 9076870070726705397868) (lf 7852564517) (lf 7852564517)) (lf 107212987154448)) (node (node (lf 30238650327059) (lf 7822230227550390878248) (lf 30238650327059) (lf 30238650327059)) (node (lf 499739) (lf 1130537658029604902) (lf 499739) (lf 499739)) (lf 1958121) (lf 107213927022636)) (node (node (lf 12886196380) (lf 7822239238048180518958) (lf 12886196380) (lf 12886196380)) (node (lf 12027736542807803314182) (lf 1099008061853302892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17249042624) (lf 954848888546885648))) (node (node (node (lf 1409359877) (lf 711654509474201628) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 747682759421771784) (lf 11745452171) (lf 11745452171)) (node (lf 8389402717) (lf 1153049058962374692) (lf 8389402717) (lf 8389402717)) (lf 3490133)) (node (node (lf 95118293049483) (lf 6715389548831227346974) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 138003206012948) (lf 134702322458773) (lf 134702322458773)) (lf 7986864231) (lf 116561319460880)) (node (node (lf 118209782210711) (lf 1134999473396219944) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 107762541969476) (lf 4362575917) (lf 4362575917)) (lf 7852433461) (lf 11677491246)) (node (node (lf 95119098552453) (lf 138550143057966) (lf 95119098552453) (lf 95119098552453)) (node (lf 1958031) (lf 1153011673687425032) (lf 1958031) (lf 1958031)) (lf 3326217) (lf 774711497837576208))) (node (node (node (lf 11074183301) (lf 7822194192156302082076) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1098963530357309448) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 1108004267937939512) (lf 1827031) (lf 1827031)) (lf 3211625)) (node (node (lf 11745222795) (lf 7822284265248361283614) (lf 11745222795) (lf 11745222795)) (node (lf 105015642742935) (lf 1062934734277804054) (lf 105015642742935) (lf 105015642742935)) (lf 15638257833) (lf 783715955829489692)) (node (node (lf 1777849) (lf 7822230229749414133804) (lf 1777849) (lf 1777849)) (node (lf 12953575599) (lf 16846094406) (lf 12953575599) (lf 12953575599)) (lf 7986667575) (lf 12886237248)) (node (node (lf 100616656707719) (lf 12080382004) (lf 100616656707719) (lf 100616656707719)) (node (lf 134705007239381) (lf 1071975467697684488) (lf 134705007239381) (lf 134705007239381)) (lf 3490077) (lf 1135001672419213328))) (node (node (node (lf 10134560903) (lf 7822239228152575868956) (lf 10134560903) (lf 10134560903)) (node (lf 4362461225) (lf 137998105100300) (lf 4362461225) (lf 4362461225)) (node (lf 1925351) (lf 129756868476998) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 10182836931262867980292) (lf 7084324435803647606824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3825639465) (lf 1130537657895387172) (lf 3825639465) (lf 3825639465)) (lf 139104127590573) (lf 10603749406)) (node (node (lf 10537312397) (lf 11543314476) (lf 10537312397) (lf 10537312397)) (node (lf 1614019) (lf 138004548747372) (lf 1614019) (lf 1614019)) (lf 1024123) (lf 14362894422)) (node (node (lf 7046766631) (lf 963875879145537600) (lf 7046766631) (lf 7046766631)) (node (lf 1108007568621101266) (lf 972885281047347212) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326247) (lf 100060390408208)))) (node (node (node (node (lf 1335429) (lf 14362001424) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 138552693194836) (lf 101716168319113) (lf 101716168319113)) (node (lf 1827019) (lf 9076861015148939018260) (lf 1827019) (lf 1827019)) (lf 3293509)) (node (node (lf 11476787339) (lf 10469769244) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1062934733740933134) (lf 31339638464533) (lf 31339638464533)) (lf 15638241477) (lf 107213926793232)) (node (node (lf 10256777044238822162438) (lf 7084369471799921393704) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558540946620442) (lf 138001057890360) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2105581) (lf 1135014320024813612)) (node (node (lf 417827) (lf 7896071250339426730030) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 140754334629998) (lf 40136939708425) (lf 40136939708425)) (lf 3219847) (lf 756691601501437968))) (node (node (node (lf 2483134469) (lf 6420223628153316507676) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 882790748243132424) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820701) (lf 1153022670817132582) (lf 6241820701) (lf 6241820701)) (lf 3391835)) (node (node (lf 94567463469188) (lf 7895981169550786134046) (lf 94567463469188) (lf 94567463469188)) (node (lf 1098977826827436180) (lf 1130537656821645332) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7986798631) (lf 138546786885648)) (node (node (lf 1237129) (lf 117659019165736) (lf 1237129) (lf 1237129)) (node (lf 4094074909) (lf 118760410144836) (lf 4094074909) (lf 4094074909)) (lf 134706483601589) (lf 107214463926324)) (node (node (lf 99517413499013) (lf 864790090944610356) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430150867) (lf 8560036922513145774088) (lf 14430150867) (lf 14430150867)) (lf 3211535) (lf 92363808899088))) (node (node (node (lf 1105927) (lf 6715398554930970476572) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 140747891343368) (lf 96218744414351) (lf 96218744414351)) (node (lf 193520556818524) (lf 1153055657374416952) (lf 193520556818524) (lf 193520556818524)) (lf 3178861)) (node (node (lf 783713206178758790) (lf 10603790366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 828752501791981604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315742795) (lf 954870333855924252)) (node (node (lf 237595) (lf 7084369473998944649260) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 138004547862598) (lf 12819226783) (lf 12819226783)) (lf 135805928259766) (lf 116561319460936)) (node (node (lf 127005338427527) (lf 9298023804341949300790) (lf 127005338427527) (lf 127005338427527)) (node (lf 134704470204565) (lf 1153049057083326472) (lf 134704470204565) (lf 134704470204565)) (lf 3440927) (lf 95662343831568))) (node (node (node (lf 11208417415) (lf 7822284264148849655836) (lf 11208417415) (lf 11208417415)) (node (lf 3020234769) (lf 1062934733606715404) (lf 3020234769) (lf 3020234769)) (node (lf 1925315) (lf 140753058463814) (lf 1925315) (lf 1925315)) (lf 3187075)) (node (node (lf 12147925139) (lf 774711501327269928) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974313) (lf 1130504672680280102) (lf 101717107974313) (lf 101717107974313)) (lf 1648378493627318318) (lf 107213658587176)) (node (node (lf 34636696838159) (lf 1135001672419475500) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 17181925592) (lf 46734412161093) (lf 46734412161093)) (lf 2072701) (lf 1597536)) (node (node (lf 3825541157) (lf 954868680561950784) (lf 3825541157) (lf 3825541157)) (node (lf 1108007568621101206) (lf 1062968268711362572) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3309873) (lf 12214255632)))) (node (node (node (node (lf 1335431) (lf 6198817663272125448220) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 85221278965768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 2056403) (lf 1108004265656238102) (lf 2056403) (lf 2056403)) (lf 3293511)) (node (node (lf 24740152582155) (lf 6715371534432717832222) (lf 24740152582155) (lf 24740152582155)) (node (lf 93091568025198314593337364) (lf 1130493676355878932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15906676901) (lf 100059182293008)) (node (node (lf 10671546503) (lf 9297978760649094119464) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 1130531062167699512) (lf 2056383) (lf 2056383)) (lf 16577896691) (lf 810743601377476654)) (node (node (lf 1466531) (lf 954858784151928878) (lf 1466531) (lf 1466531)) (node (lf 12175328511995280900106) (lf 972854494452875272) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3449251) (lf 819741997224149008))) (node (node (node (lf 4630814725) (lf 756690505747988508) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 118757658787848) (lf 59926403915789) (lf 59926403915789)) (node (lf 16980353237) (lf 1044953871946678310) (lf 16980353237) (lf 16980353237)) (lf 3408225)) (node (node (lf 1171471) (lf 7895990176750040891422) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 1130494776001740822) (lf 65424767508519) (lf 65424767508519)) (lf 15638257831) (lf 1335312)) (node (node (lf 14564139159) (lf 6641611587432091074604) (lf 14564139159) (lf 14564139159)) (node (lf 8389107741) (lf 1062957274601717828) (lf 8389107741) (lf 8389107741)) (lf 134705544077493) (lf 12080144436)) (node (node (lf 8412526037914533249156) (lf 1135006070465986612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1744981) (lf 972878683709046792) (lf 1744981) (lf 1744981)) (lf 3195157) (lf 11274616848))) (node (node (node (lf 4764803079) (lf 7822203199355556839452) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 698140415009931276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 23623114844) (lf 1044953873959944260) (lf 23623114844) (lf 23623114844)) (lf 3342701)) (node (node (lf 1140957193) (lf 9298113863140357341214) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 137999715713060) (lf 35737953558581) (lf 35737953558581)) (lf 1941613) (lf 13087506460)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 138005084799046) (lf 12953575609) (lf 12953575609)) (lf 7986913385) (lf 6443073603)) (node (node (lf 8486322021408760414342) (lf 12214435894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9002984002601856041108) (lf 6789140486433576091660) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260709) (lf 11677319184))) (node (node (node (lf 9740205138888510980100) (lf 105563585773596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369119578441187344) (lf 1107970729880502284) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1876069) (lf 140753059381352) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 14295474325) (lf 6715398561528040243240) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 137999849930790) (lf 12416639145) (lf 12416639145)) (lf 16040943791) (lf 11274616867)) (node (node (lf 10551960982613777399822) (lf 117659287601196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 1130534363923857512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 114852565098911132447113276) (lf 711654505045000208)) (node (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 778333) (lf 9076861010750892507148) (lf 778333) (lf 778333)) (lf 3277113) (lf 963875879145439248)))) (node (node (node (node (lf 1597579) (lf 711654507863588892) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 1130484879457419272) (lf 3154485291) (lf 3154485291)) (node (lf 9224371956932425629850) (lf 972885282657959972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440973)) (node (node (lf 42334217707533) (lf 9297915704756752678942) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 1130504671472320532) (lf 134702322573477) (lf 134702322573477)) (lf 1892455) (lf 10939334672)) (node (node (lf 14429642887) (lf 864783493874843688) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 1130537659237564472) (lf 1400987) (lf 1400987)) (lf 9224480056519836713138) (lf 95663954444323)) (node (node (lf 88255274378863047984037892) (lf 116559910174766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052438445024641036) (lf 8559928836122088685576) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3178761) (lf 954849988058529808))) (node (node (node (lf 13221568645) (lf 6641602571436743295004) (lf 13221568645) (lf 13221568645)) (node (lf 129753983303844) (lf 1062934733338279944) (lf 129753983303844) (lf 129753983303844)) (node (lf 1826911) (lf 972885284000137272) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 9961448981879765196810) (lf 98966650126366) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101717107957927) (lf 137998776188950) (lf 101717107957927) (lf 101717107957927)) (lf 1108016365787996326) (lf 878294296783290396)) (node (node (lf 14563844233) (lf 783720899605282860) (lf 14563844233) (lf 14563844233)) (node (lf 4362592287) (lf 1130538759554515012) (lf 4362592287) (lf 4362592287)) (lf 1103514964915290292) (lf 13087719478)) (node (node (lf 88859811120682653817520134) (lf 116560312827956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12544308438262509879316) (lf 1153029265873731592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3277079) (lf 864785690750451728))) (node (node (node (lf 2617434119) (lf 95667980976156) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1130504670935449612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892581) (lf 1153049061109858372) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1130531060825522212) (lf 4362543159) (lf 4362543159)) (lf 15906726061) (lf 86867861594142)) (node (node (lf 51129237020685) (lf 7896071249239915102252) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 17181925446) (lf 565315) (lf 565315)) (lf 206716105818216) (lf 622659)) (node (node (lf 31338833174565) (lf 138550679928886) (lf 31338833174565) (lf 31338833174565)) (node (lf 65426780905495) (lf 972878683977482252) (lf 65426780905495) (lf 65426780905495)) (lf 3211559) (lf 98962489376784))) (node (node (node (lf 9740205152083120300036) (lf 963856087936237596) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282405043) (lf 1130494775464869902) (lf 12282405043) (lf 12282405043)) (node (lf 7047258149) (lf 140753998905462) (lf 7047258149) (lf 7047258149)) (lf 3383707)) (node (node (lf 117108525670533) (lf 783718700582027304) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526441) (lf 1130531060959739942) (lf 12953526441) (lf 12953526441)) (lf 16040960233) (lf 783720904101576748)) (node (node (lf 1302685) (lf 7896017207143898185774) (lf 1302685) (lf 1302685)) (node (lf 125357547602052) (lf 1130538761970434152) (lf 125357547602052) (lf 125357547602052)) (lf 1153060609606975708) (lf 810733698323546128)) (node (node (lf 7046766601) (lf 963886874261880908) (lf 7046766601) (lf 7046766601)) (node (lf 680011) (lf 9076626824669780443150) (lf 680011) (lf 680011)) (lf 3375425) (lf 589840))))) (node (node (node (node (node (lf 1106053) (lf 116554675683344) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 16912449612) (lf 101716168335497) (lf 101716168335497)) (node (lf 2056413) (lf 972885281584218132) (lf 2056413) (lf 2056413)) (lf 3178821)) (node (node (lf 9597722763) (lf 116558702215196) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 118757658837006) (lf 16308920467) (lf 16308920467)) (node (lf 6778560549) (lf 9076897092324469669996) (lf 6778560549) (lf 6778560549)) (lf 107213658325008)) (node (node (lf 47830836371475) (lf 810740298346299432) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007677) (lf 140754334040102) (lf 1007677) (lf 1007677)) (lf 2105583) (lf 94563100622883)) (node (node (lf 303139) (lf 819750796135940142) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1108015261108060268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3162371) (lf 85768349646864))) (node (node (node (lf 2483101701) (lf 9297870667660967264284) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1130494775062216712) (lf 15772016811) (lf 15772016811)) (node (lf 6510321693) (lf 9076861023945032040484) (lf 6510321693) (lf 6510321693)) (lf 3359063)) (node (node (lf 95118293049477) (lf 7084324430306089467934) (lf 95118293049477) (lf 95118293049477)) (node (lf 828761849185206420) (lf 1044920335634071572) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449927751) (lf 10939531280)) (node (node (lf 7896026205551422750854) (lf 11274911784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 138001863196740) (lf 4362575901) (lf 4362575901)) (lf 68727329169461) (lf 13087653934)) (node (node (lf 125905692598437) (lf 819754094670823476) (lf 125905692598437) (lf 125905692598437)) (node (lf 130856783528078) (lf 6789149491433807593480) (lf 130856783528078) (lf 130856783528078)) (lf 3178765) (lf 783718697226534928))) (node (node (node (lf 13221666949) (lf 9297933718055750565916) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 1130537656016338952) (lf 3154436111) (lf 3154436111)) (node (lf 14967038111) (lf 140751985377336) (lf 14967038111) (lf 14967038111)) (lf 3228009)) (node (node (lf 10671480967) (lf 7896071241543333707806) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 1071941933532561430) (lf 135801968320663) (lf 135801968320663)) (lf 15638241449) (lf 878297595318222876)) (node (node (lf 14564139145) (lf 810742497369554988) (lf 14564139145) (lf 14564139145)) (node (lf 12953575583) (lf 127553751547974) (lf 12953575583) (lf 12953575583)) (lf 135805995245751) (lf 12885450816)) (node (node (lf 127005875314855) (lf 138550545711156) (lf 127005875314855) (lf 127005875314855)) (node (lf 134704738771141) (lf 140751984984072) (lf 134704738771141) (lf 134704738771141)) (lf 3522845) (lf 11543085072))) (node (node (node (lf 11208302727) (lf 819740900531290140) (lf 11208302727) (lf 11208302727)) (node (lf 3154452497) (lf 118757658820620) (lf 3154452497) (lf 3154452497)) (node (lf 1990887) (lf 130856380121158) (lf 1990887) (lf 1990887)) (lf 3424633)) (node (node (lf 10182981046450943836164) (lf 774711499716657192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362543145) (lf 1107975678689460260) (lf 4362543145) (lf 4362543145)) (lf 1135037413930598572) (lf 13087522846)) (node (node (lf 14832345237) (lf 954857684640301100) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 130856380489838) (lf 1663171) (lf 1663171)) (lf 2072827) (lf 138551552344160)) (node (node (lf 31338833174537) (lf 105559559340096) (lf 31338833174537) (lf 31338833174537)) (node (lf 999917878962176150) (lf 1153029266142167052) (lf 999917878962176150) (lf 999917878962176150)) (lf 3178801) (lf 100060658843664)))) (node (node (node (node (lf 1597573) (lf 138546787385360) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 14362083414) (lf 128105521160357) (lf 128105521160357)) (node (lf 2056415) (lf 747680006213517334) (lf 2056415) (lf 2056415)) (lf 3162439)) (node (node (lf 7453250302387237781643) (lf 138548935098396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1071941932995690510) (lf 64325255864357) (lf 64325255864357)) (lf 15638241445) (lf 95668450738192)) (node (node (lf 10671546515) (lf 819747495990444072) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 118759605100600) (lf 1564851) (lf 1564851)) (lf 2105577) (lf 11543085091)) (node (node (lf 1351843) (lf 864786792409727022) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 1130538762775740532) (lf 57729259986953) (lf 57729259986953)) (lf 3227907) (lf 774706000279355408))) (node (node (node (lf 4630618117) (lf 6641584557038233780252) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 1130511267736879112) (lf 3020201997) (lf 3020201997)) (node (lf 8389369933) (lf 972885282792177702) (lf 8389369933) (lf 8389369933)) (lf 3539291)) (node (node (lf 94568470126730) (lf 9297933719155262193694) (lf 94568470126730) (lf 94568470126730)) (node (lf 1098979476296204436) (lf 1107970730417373204) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6912794663) (lf 138549404860432)) (node (node (lf 1515671) (lf 1134999473396383784) (lf 1515671) (lf 1515671)) (node (lf 8389107765) (lf 138003206406212) (lf 8389107765) (lf 8389107765)) (lf 139104664461525) (lf 98962489499700)) (node (node (lf 125906229502117) (lf 9298023803242437673012) (lf 125906229502117) (lf 125906229502117)) (node (lf 16309199059) (lf 1153012773199069192) (lf 16309199059) (lf 16309199059)) (lf 3244303) (lf 92364077334544))) (node (node (node (lf 1006706695) (lf 7084333436405832597532) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 140754333794312) (lf 131403384971431) (lf 131403384971431)) (node (lf 193520556818524) (lf 1153056756886061112) (lf 193520556818524) (lf 193520556818524)) (lf 3195245)) (node (node (lf 9346855575561) (lf 954849988058906654) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 1130504672546062372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040960235) (lf 107212853477404)) (node (node (lf 253979) (lf 819749695282135084) (lf 253979) (lf 253979)) (node (lf 864796144030826654) (lf 130852286480454) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805928128694) (lf 138551552344136)) (node (node (lf 6715398561535624495238) (lf 105565330604086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9003002018649834406084) (lf 9076861008551869251592) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178789) (lf 954858784151683088))) (node (node (node (lf 747680011046158471) (lf 7896071240443822080028) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 4362444817) (lf 1130533258238197772) (lf 4362444817) (lf 4362444817)) (node (lf 1990851) (lf 1108015258624950342) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 99516339626131) (lf 9297933724652820332584) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 882796796832153638) (lf 12416639157) (lf 12416639157)) (lf 201218077835310) (lf 107213658619944)) (node (node (lf 10551816850382935736334) (lf 11543347244) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 42336097181701) (lf 1062977065811017832) (lf 42336097181701) (lf 42336097181701)) (lf 14020088513050675347548) (lf 16912769148)) (node (node (lf 2751766537) (lf 9298113881832055013440) (lf 2751766537) (lf 2751766537)) (node (lf 1108007568553951382) (lf 1071975467966119948) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3424565) (lf 105557948629008)))) (node (node (node (node (lf 1597575) (lf 6346391615862070296604) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 698134917183275016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728667) (lf 140751985098774) (lf 1728667) (lf 1728667)) (lf 3342663)) (node (node (lf 24740957888523) (lf 7084306415907579953182) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716973740197) (lf 747682760227078164) (lf 101716973740197) (lf 101716973740197)) (lf 16443547845) (lf 100066497314832)) (node (node (lf 12282224791) (lf 100066832859176) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 1062950677531951160) (lf 1466539) (lf 1466539)) (lf 16443662547) (lf 107214061240366)) (node (node (lf 1351717) (lf 963865983540887598) (lf 1351717) (lf 1351717)) (node (lf 1925323) (lf 8559919828922833928200) (lf 1925323) (lf 1925323)) (lf 3514795) (lf 864777994168942608))) (node (node (node (lf 9463472261) (lf 9297915703657241051164) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 138003205914632) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832803997) (lf 140751985229862) (lf 14832803997) (lf 14832803997)) (lf 3440993)) (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 1130504671606538262) (lf 65424767508503) (lf 65424767508503)) (lf 16577847527) (lf 548880)) (node (node (lf 1220745) (lf 7084333445201925619756) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 1130533261996294212) (lf 1564735) (lf 1564735)) (lf 1135041812513980628) (lf 13087703092)) (node (node (lf 8412526040113556504708) (lf 12080218164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 64327135043605) (lf 8560117987306438590472) (lf 64327135043605) (lf 64327135043605)) (lf 3277077) (lf 783720896249823248))) (node (node (node (lf 1543626759) (lf 7895990175650529263644) (lf 1543626759) (lf 1543626759)) (node (lf 1071952929991475342) (lf 738675560435449868) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 876647) (lf 1062968272469459012) (lf 876647) (lf 876647)) (lf 3162479)) (node (node (lf 1224988445433233416) (lf 116558836432926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 118758262923300) (lf 31339772813353) (lf 31339772813353)) (lf 68726792233005) (lf 783713199668355102)) (node (node (lf 1269899) (lf 864785691287486508) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 135250333057094) (lf 17248559295) (lf 17248559295)) (lf 7986913337) (lf 13087014988)) (node (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002017000365523092) (lf 9076536751577721241612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309861) (lf 864790088797028368))) (node (node (node (lf 79791760605864921497911300) (lf 85767007830044) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1369129474045837328) (lf 140747891376140) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 7315726437) (lf 1108015265201700972) (lf 7315726437) (lf 7315726437)) (lf 3473789)) (node (node (lf 12147925125) (lf 7084333443002902364200) (lf 12147925125) (lf 12147925125)) (node (lf 106115288703145) (lf 118758397141030) (lf 106115288703145) (lf 106115288703145)) (lf 1958119) (lf 11275624488)) (node (node (lf 10671546511) (lf 11543511084) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115943859833552900) (lf 1099005862830047336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141304224719085) (lf 756690501989793808)) (node (node (lf 57727112224777) (lf 1135012667535917120) (lf 57727112224777) (lf 57727112224777)) (node (lf 761939) (lf 1153051256375050252) (lf 761939) (lf 761939)) (lf 3359035) (lf 105559559241744)))) (node (node (node (node (lf 7158066364012550996100) (lf 711654508132024348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 698140414741495816) (lf 11745468587) (lf 11745468587)) (node (lf 1810525) (lf 118758262226980) (lf 1810525) (lf 1810525)) (lf 3457357)) (node (node (lf 24740957888517) (lf 92369580261406) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973625493) (lf 1130511268542185492) (lf 101716973625493) (lf 101716973625493)) (lf 7449944167) (lf 13086818320)) (node (node (lf 14429905047) (lf 105564391079976) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 1107986673805738040) (lf 2056363) (lf 2056363)) (lf 2007157) (lf 107214061436974)) (node (node (lf 88255274414891845003001860) (lf 963865984212058158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124504285601153036) (lf 1152999579059339272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3211529) (lf 86867861291024))) (node (node (node (lf 10000375941) (lf 6715389547731715719196) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 1130533257969762312) (lf 129753983303820) (lf 129753983303820)) (node (lf 6510338135) (lf 118759604404280) (lf 6510338135) (lf 6510338135)) (lf 3539297)) (node (node (lf 9961448981879765196806) (lf 7084369466302363254814) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101717107859607) (lf 138003206029334) (lf 101717107859607) (lf 101717107859607)) (lf 1908841) (lf 774708756574732316)) (node (node (lf 14564139157) (lf 95669054717996) (lf 14564139157) (lf 14564139157)) (node (lf 4228309023) (lf 140750642962500) (lf 4228309023) (lf 4228309023)) (lf 9298262528114529304756) (lf 105564055797824)) (node (node (lf 100617059377319) (lf 963869282746941492) (lf 100617059377319) (lf 100617059377319)) (node (lf 12544308434414017740820) (lf 118756383178760) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391773) (lf 94563100622864))) (node (node (node (lf 4764917767) (lf 7896017197248293535772) (lf 4764917767) (lf 4764917767)) (node (lf 3154485289) (lf 882790748511567884) (lf 3154485289) (lf 3154485289)) (node (lf 1990885) (lf 9076861041537218084932) (lf 1990885) (lf 1990885)) (lf 3309935)) (node (node (lf 1220629) (lf 6420241649148895789096) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 1062939682415673380) (lf 3825655849) (lf 3825655849)) (lf 16980484325) (lf 107212987695134)) (node (node (lf 10478164980977407000588) (lf 864785692898099244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 127557845606504) (lf 581699) (lf 581699)) (lf 206716105818168) (lf 1597516)) (node (node (lf 22542605918217) (lf 1135012667535720512) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248672326) (lf 8560117989505461846028) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227943) (lf 1135006070465789968))) (node (node (node (lf 11342520455) (lf 85768350040092) (lf 11342520455) (lf 11342520455)) (node (lf 12148170899) (lf 1130504671069667342) (lf 12148170899) (lf 12148170899)) (node (lf 7315693637) (lf 9076861061328427384936) (lf 7315693637) (lf 7315693637)) (lf 89620666875920)) (node (node (lf 117110136348821) (lf 9297942731852075089960) (lf 117110136348821) (lf 117110136348821)) (node (lf 864792845495992488) (lf 1062940781927301158) (lf 864792845495992488) (lf 864792845495992488)) (lf 17248936173) (lf 878297596391964716)) (node (node (lf 12953313437) (lf 810743596881182766) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276495052932) (lf 140754334580840) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1153060609606910172) (lf 819740897712504848)) (node (node (lf 57728185999369) (lf 1135023662652096588) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608356753915930) (lf 972885281181564942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408193) (lf 116553870311440))))))
set_option maxRecDepth 524288 in
private def p22871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7460c881d082d305440b441b7831e06da0dac18f036906c60c781b08367063c0d941cf8322073a1bdc36506f5134e2b584d28afb159c2be457b8ace15ea144c195051105ee0a9817a8b03159c2c04c97866a325a1bec36506f90de61b2837899bf01b466f467186ca19c2087c10f003d34160f28d049b5b124c6c14c9f8692327a6d5c067040e35ba2f2c5fb0bc936a60fd84c29a0b06241248d0487db12841f64da79ab2130a6d2c41307dd368e0c882c1097607426b7c1911add36861dc8d9f8c6a188633a862086eb0d741ba41bd831206f26cec0cf00ed075e0368191058e075a6b6c4911ad9366e25083849b3314542a64d97818a007a6abc1891aad365623d849f0985364e2508d588547145424b82a29adf12ec6b74cff8976152a2d5ccff0b55183e2d2860f0985364630785a48b4701cc11985a304ea18c42f645db8bb619b42ce80729a7b034c039466f80ba34f2332c4cb09d9193e337864e8cb7199432d4d8f846611fc1cd8d809b1b179c13a465d85720f7432e8d668cc313b42f285fb0cc10dfe24683c906fd17de33e85f7061935960c481e31ac9362e2d285fb0c2e0e0a6c4c27d054d358603c8d0b07b30acc6b343d587aa100c1ec407d80c2358403e4d87817616bc309440d882610341f24d85862e094a68cc473044e13d412c46098c1219bc0308d188bcf179c2ed4d63896a082c6b145b98cda16e26c1c36500860df203ec18900f9360626584d89aff05940554d7d81b204326bdc35f057235346b38d5b9ab61852255c4ab070935e6222841c9ac335842f24d77894e13b26bac4a7070935ce0b2803f01550fb61f685e49ae301541c241d5832207526b1c48d0991341e683807485470f34151853c9a33184468a44ad80aa358c03a407d895a346203dc07b000201f26b7c2c103a90dfe1b2837e9adb14542bb85369ad7089c1904d079a0e18226b4c5150a950dfe023837e9acf062425781bc99bf12d466f4d0d83120acc686807a9acb091c0dd4d638b4a35862fd86171a29357e0038017092e0f1c1bf4d559aaa01e26aec59d00f1356e31885e29ab30e1467986429aaf09240dd4d558b4a0fb62fd861707090e0e1af838287d70fac20583ec9aa70fc41d683e899f7125c1e38cfa8c830d943204d51805201e26a7c03f02ca34826a6c4ab07ba0e1a6a5c6491a9301e4168c6310b450b3e167830f05a1351e01b8d2a9a8b122c2644ceb830e33aa6a1c537050214ea69fc1891a7d35062ef85af8cca16ba69fc4a300ba06f269ec18901b20acc0de865d821a17842dec65d0b7904060d48101055d34ee22283e48a8303d421b83d28a77150422f853a9a73148c29289ee9a6f126c0db4d358a2a14e2699c515092e14e2325c3490591183e2fd864a846b19b43078384833b061c0168235033934c628a8cb09a5f03fc1554d2d810e0332695c0870159154e2b385848a9f153c23385529a5306440ebc4bb03ad19a61a28cca8be319a42f84d27847a090c11080aa9a4b15342a582c707cd348e16183e69a43021c0554d1f82ae054405543af875e147268ec1930442007a68dc3851a0201ea681c0551a05346615a81bc9a2f00542394d15895e0e161af83849a270d7c03083869a2309f41904d0f832212e42394d0d837a342e2cc859c9a13018c67445d18ba2341e337859e8c8f191c2f5c6650bd5341626181bb0b32190a2f3c66d0bcd340e1af838500ee34063078cff8cda1672556cb1d051a2ab267ec5211209188e334862299f70d9401e837e99ef10cc6648cf699f318d42274cf7886615ba67ac32706a5199e2af85958b2a199a1b9c35d06e533ce336860e99e30ad44874cef830e06722b7c5650add33b62b48517083933ae146847d0062067a674c21f011a0332673c5330af902ce08c844702f502be057800901653396297852908e518a619984d70ae50f861f086290b99338e0c7803b09320a8410681b48b1b011c1bd458b800a16342c54ce1811602b266fc191057e08240ea4cdd88fa067266dc15903093366046824d0199335e142832099ab09f416545f38bb217ca2fac65d0be90e061b2838099a70d940c78049003d16d633785b48caf19b432b4a8f95222a3c20e4cd18bb21912338c49b00920df2306c6310c19176633785d08aa314542a845938b261762047c157011d172633885c88b3717242cd863308a1333e0c881d6999b032c12c4ccb843e0962664ccc108a1331e30585a98cca16a22dbc65d0b6d194633286508aff159c2bf4cc58cde1822313c67d0c4d330e2df8634998319cc31a46718cfa19c2314c5950c5132fe2f788cb197b060c41445ef830232f22e0c5ef0cd2170265ec17d10e932ee291832f0ae132e610f8254996f11742a64cb58b2e19e2659c09109aa32b2658c4b70a9932ae1968caa84bb0c5c12e4caf832606541904cad843e08fa64bc565192d32ae2b284330a4615c2654cc9906a5329e2ff85bf8cea16fa652c1a30475328e1b3836908391a7634f869d003d32861d483e0993f09f464ec21f0641326e0a6843302c1326633985fe992f10cc2b84641892e0dfa301c5cf0b3319b42ed45898b32180a22dc5890c82116a64ac3ad07a519ce33a8672992717f4648c67d0b911716048823e8b2f165c2e24c8f829a109c193816088ab053c220833d02e5114e22a83f508a53236269831d0839) (q (ReplayFast.packedGroup 6 0x96e22283a684af096c18882569c5306fc1674e2781ea0f421ffc58907fd38963398dd69c4712ec0e84e21884a181270fc0eb1c3b0ecc06e4e1b80d6073a047c399011d386624a81b29bef037c6fb4e17892a06c270ac1bf04a9384e24c84950b01189621786249c23070400f4e0f8392192a706c4e109ba11ca705c67b1bad149e19785270ae138260d182a69c0f09f415545f1993215c22e6c5f10b99381624b837c9c0712e40e8466b8b1219aa700c23f047612540da4dff81e60aaa6fec577047937ee0d182a89bf30eb41f34df78a3e0aaa6fac06b003d37ce271857e9be302446f7c4d5047d37ae18b823c9bc30c4411e4ddd885614842b84dd78a42325a607c3c30839170e1ce861b0b8519de24c81b0873f19dc30d839e97530f2c29d4ba3837e094a5d0c4c117990176607805d00c2017c5d0405d981e2ea402e8ba2981f01440298055181d372e2438ddc9a7b013c69e4dbf9bb6174403d4b899a2214f2241c3b70905115e22b83a5171132360358c8c9aff0acc1744d1b808206ca0cdc28d033532260f78485052601cc2e8819e990b01146f54c7f840a06d2637c3210a320a2215fc06d057e075262fc2d100e5309e0228499054a06d2602c0d31bdd2fd623e8ddc979f126c6df4b89980a115c5c48c7f0a0632225c4cdd7179e034c0fe8dd7179e013c637838f0942346a22bcc851bc2115c63f8b8917ea35fc62f8c271b3b11f424f8dcf1bb931de011804f1b39317e63b8dcb05a2192462f4ded80a6355a6e5cd7f17122fd46f08dd7179e321e06a807a98bf35fc642845718fe127c6f084c31a8211d423c8c5f190e0f1c6dfc0490701369e30780769aff115c63f8dd71afe2f3a5c4c45718fe375c5e78b891aff0e3c6374d559b7e067a5c4cc6f1bae2f3c02a8c8508ae31fc24f8de11712010c62f8c4b88f6369a5c4cdd7179e01546428de1171230146ba86170b4a01e46eb8bcf004e00a46138c5f181b126c6c14b89810e375c5e78b89004a35fc6064c3b893e369a5c4c45718fe375c5e78055190a127c5c444579bae2f3c22b80d517ea2e1c62f802918de372c64284a700aa2e266f08d54846b08d42e74b87891a360a22bc4571bc232146eb8bcf17122e1c63780551be2372c1c68bf518ee317c011837f181a37d42cf859d0bb216646ab8c3b096a01ac6f98c27045e37740cd8485051a321c6f68c4a9beb375c5e78bf5004601ca6f8cc8518de37846f88dbb187537c66f88c5f190a31bc2538dd7179e115c6f08b89170e01ac6f98c27004e340a6f9c0491b910f3602383cc9be3321463784a71bae2f3c6f08def8052340a6f6c2091a8937261028dc89aaf12a46ab445788ae30126f5c20f091e13c614f81b488af375c5e784570052009462f8c0d06fe31da277c28f1bd5115e6428de10496375c5e780d3009e37b42ce865709de115c2784ded9bae01cc5e74deb890a067a6f4c38d0709379e07c82aa9bcb09f41664dbf9b7e03a26e5cdd7179e372c1c6804318bd378e30a838480eb01d41c24de19bae2f3c6f081ef184d372e6eb8bcf071a372a6f0cdd7179e37840f18c3a9bc307646eb8bcf03fa31fc2478d01896a132203acd0100e9377e02c8cba9bbb00b41178cee9bb700cc146819e837b017415981bc997702140688cba9bb312640da4dd7828631da6eac27d06920b3264ac0f91929374e08980dc9ba3123c0d94dcf8bb219142614d79875a35e26e6c061095e355a6e5cc5f091a0df26e4c4b5091e371e0ea81d3036a327c0d94dc5893606d26e1c311047d370624d81b29b7f16dc2ea4dbd894607ac0dd4dbb895e018412485e4991b0944646455189760b1c2a84db986860d6a6dbc44f0b23164431a4d8780b635d41258d86817f12ec0e940bd844e11ca001c0bf000602f26dac44902f513462688089045136ce0f083d8998f11fc042802f0466028c66383729b6333cc68a448389060dd26d7c449069605ea6bdc2470375163e2c780ba9977091c65d4641896635a22c7c5af0b1d0f361e6864095ab2b4c56a841c9acb350423d80330c8a33141ba4d4d80b2091c25181ba9a8311ec2614d259a2a34366ad8d669a0b016c66e45e58bca3452673c399003d337668a84af048e179265dc0bb1a8206ea2f2c6170bca06ea646c4b903a519f62db80048ceb109c227466d89763492331c1e71a1919762518d048c7b11dc6d4463b80c21972318c56b191918be0298d648c5b01846bd462b86be35321ecc06107b118a60c38cdc8c4b159431441618ace339a0a6c14d02c105be0a7816e82eb053c0ba45758aca15d20d0c1870341066e0c3819a833f061c0cf4163829a058a0afc14d02bd0dde1ae837682e7053c0b94171829e05c21c3c35f070d06ee0c481ba8c0b159465d45718aca15c21c4c35f071115ce2b285728b8f18142e3461f8c7a18ea2fdc63d0c4916962fd85a48c2b18c430a461b8cc6187a2d8c6630b61164633a8590861b19d418646198cea186a2fcc67d0bf10e5633683948b0f19b42c343ff8c5e0ffa2fcc62b07fd164631683fe872b18641ca430d8bf20c32002c5910009163e2c780048b0f161c0024d7580b635d26b3c0611acd34de0c78d36875f15a41d7419d8902067268ac0611a2902ce0a980b299d707d4675458d86ca163266cc06b19b103760aa80dc8a3b15a428e4229832608a20e9c19103a5) (ReplayFast.packedGroup 6 0x9dc0ec8acb03de07c40e984b5147109de6f18a97063a08fc35f88e718762a3c0ab8153033a174c2f58e5f04ee033450c42779bc6239c547819d0ba617ac06a827706a237b60a881530309378e54b831d047e1afc4738c3b151e1024208841b082e18c40108a57142e12040f78cef0b9e16646f18e5d1bda296272ec4cb14ae120401081ef19de176432285cf030e00340078e5d14d212d41048e6314be0d74732845b0a26131c2394e65894e298a731ca5b14ae0c640238a53054e0a344a54e5d893e130c1c78a629afb01446be4de3863a08fc0ab815311be092c0668a50952f0c7411f86bf11ce30ec5478de314ae39740ec81f103b629a454b8a589cbb2cfc528824b0102237a6f1c6bf007a0c7411f88e718762a3c0ab81531bc639740ce85d30ca217ac6c78e5f019a2a0272fc24b01a209d272ec03d02ae054c568839b1272092c729c0cd14f1378e01e8e5315a20e6c6f14e5383b200f40f881db1bc60e6c5988a9715dd378e729893898772a3c5388ae31bc63974520803d16720e6c47481f103b630ea72ecde314e203540f787a49bc71204538802103b206742eb82d10c1a378c01e8a4101aa07640398055169d378e538802116720e6c1b98de3010229026f1c38d169d239e35f831d047e05540ab8cd30076239c59c8a7114820e6c11980d50f7d30ee5808b73152f12d40e948e782ae055466986bf00760c7411f84cb152e239c52f8a1708fe378c52c81d3096a298c534838d00aa07f461d4de383c6378a473c23311ce0e6c49c88e91ca7099c3df48e7846628b46c88aef03a612d45928b31071e07f44734d918492078c46f4a97808a00ec0ab815519a600840ec81a91ca608cc54b8a2d01aa364457782490952014c72cc2750bce06ea6c8c1d902ae05546698201040a2c24598849f1caa18f46c88c869cab0e3c5924a97846605441cd847f1b1e24e442189430ca60924306837306ee038c54b8a1b040a0e445534e5383b2132c01d815702aa334c52f8a1708fe378c52c820514d2127c72a4de3849212a402986618cc206ea35fc31d047e055418981570d7e394c0c7819719a639c400f8de31cb208cc72f8a7114be298c52c8e5d04aa09245348211142e0e3438b4e59863a05441898a6d17022cd45a58e5904aa2bfc124871b01421b1a72cc4a7005e07641018205147a2dbc06a838d00aa01dc6c88d409bc70c7411f8e5302ae05540c7801f02a21c243608e59063a08fc0ab81551ca6063c00f81970d7e0c4c72f82551bc5394e35f831d047e05541898157151e1c246f182550322007c7318e5314d2143c53b4e6382a2398a72cce6114d9378e59f8cdd883610441d34b3f82ae054c0664a8f951e39645364a8f845e08cc56f4a7b94f6092c1238b0094f7106c2088409082e29ec1248a8e8d7f0c7411f81550626055c59f8de3074a094c73286bf19a639c473a8a5914a2297c531805919ba0e2c1c68a690422285a73ac2331cee1bfa35fc313063a08fc59f83a504a6378c0aa81571cea08cc35f86ff003e0d9473bc70907362bbc1238a809ceb29645288a57048e08c437f46bf863a08fc6f1815104661afc384809b0d15399659f81d91ce214147324e7182aa055c7384e739a1601da738c1b3031e118400f4e6f867a0d4a384c15502ae1c24385801e95972b2c0ed81ef14492b2e56581e31445399673281f103ca2b2a732cadb03b62bea6f1c31d047e2cfc0aa81571bc6007c7328b3508c60df2732caff031e2b7c0ed8a6d1b96173c2cc8b4b095e01847324de3863a08fc59f8aff14da0d9459a8b4b005e12bc0308de315be08bc24381db19de173c2cc8e659af60e945464de395fe2d2c2578365166a00bc23081b303b2378c5b78211147a03541c68d029bc7076457f8b4b00c212bc1b28b350716378c03084af02ae054c2f18d4d03762a3412280cc967f05540ab8191003e0d942308b3f14da2cd45a5802f1cca2b7c0d981d90406081451e8b6f01aa0e44736c4a11a0539960a8822f1cc939ae2828b6e967f0d9472f823109021c2c59f8a5f14c600d42828a6909420e2c734c1f11ccf373c3144b3f87360d942838b3e9cbf11841b281511cbe08cc732c70b1cc71b04730c09b0d19397e52f8a6314ae11fc0d981d90406081450b8a6900520e4402a84a11a96130a729c31d047e29b40aa815714e239740c88e53003e07640f884610366295a72eca7114da11dc18e823f02aa0c4c0ab8a5904aa092437f823114ae334c52f8a631cb701841c5865c8dff05540ab86ff0dfa007a729c49f08ee05540ab8191003e0d9452f8a630716130c3218cf31cae394c72cc23114ad395e0c8815502ae395c0ec81fd142e00ec00f84610365395e0ab815519a6297c24f81911caa007c2308a6303660e2c1018d71142d39560ab815519a6297c010803b142e0e44261864905a201e402a8a629ca7298c1c5870482c310d40b041b1854206c2728c0a102c5393e0df82f50431048e0c9819104a504860908123003d393611282589c97137c26d84729c9314ac29884729c8f10fc4fa4e4588ce117429e4e43837e192c10c83170a060952720c4271c6d38fe2138e3d9c6e38ee66184509c73166c0ba4e2787e2389a6d2c4451b4a0e9a71bc3310132058a71ac441119538ce21c857e9c6303cc1574e2f893206da716c1c1042538ae17a81c50425))) (q (ReplayFast.packedGroup 6 0x334c11d8adb042e08bc6c8465f8a16016a326c0230052297a307c50100b5127e02d8501093e016c307864d07220e3c1b98a628cab0a4c470437381aa008c0fe841b0822102420b8ad5164a2d3c5a1822f17ea124c1bc85d30bae0f1c2f582d116a609d41b98555048a092455d8b5703ae2bca307c49f02aa055c669860f0ca728b41c58a308c1f055c0aa8cd309b30e4472a446b88d6139a24fc64d00b6140430781fd02aa055c5338b671686008c06a849f1b3a015456b807719a60b4426c8b2a8c9b28d4307c05b0c1b14342f6c1510626054c0c285a9828a0d6a2d3c0610cb9168e04280d11b0d16860f88bf48b2713fc52644d98c923502266c055070d12962678d0e88eb124c1be446583e601e20d8c46509cd016e02d81b1075728f413bc14316c506c602d831d047e1afc13b8b35001e00340108a6d03622dbc1c881fd01aa0eac6818b4a875712845a541b1966a0eac56f81b106ee11d20d8c48f08360c7418981d903c607e457f8b17096a074c0d8847309a6323468c4475966a0eac56f848f08ea16746798b4b1a2a2bfc1028d0088eb035403b805516950eae0f78dcb0bae0b446438377871a2d2a13bca6d0042012401e8a8f15be28f40f780d504ee00842c98b4a86e70144039427783de167c2ec8cef08ea12145c28b63032f0f1c1bc405b8d7e0c7411f827706e6016c0cb8417081200f401c83d10076129411983770736259c551815110860c640718943072b05041534377807a2caa0cbc05b06e628d2051c5031499016e1b9831d047e1afc13b8143142a12941198021029605440a9819706ba11fc1cd8707108622a41d2896b14321104213844d010a034431980a30b4e16a43058a3106ee016c2c383ab0bf213341ca4197863a08fc35f827706e6050c25280210b4628b40c380471436065c518835f00b60e9450c808509b1016e02d83a5143106860f885051471065e2408197046606740d081d9159607c414984b91472351452244d99436173c2c380d90262287a252c021142e00f401d803914be2a3c52b84a514d212c426c80811a8913665298a5714be102418c841714e60ab41eb84d8894b11fc0f886290bb21914531838b0942130a1b9c37314c60dcc13b86bf00420e9452880d30bda1414534437384ee1afc01080d5094a0dcc2d085ed074a2a222f6c05508ee07f41c784a11b4d168602a80d5004216842f68b3100922b6c0f7819d18be175a2f6c0d5071a116a2d0c47703fa0e3c250860f18ed0dce0108b4703fa0dcc2cf83a51a7a2a0a1b9c477083605542088409082e055c66285d9033a2b546698b2507360e441b9459380aa01ca252c50504ed116e1cd8cc683630c6420b8d6f036109de35f800d001e0c7411f841b08220c4c2048319082e18c413b82550b42076425281ef03fa07e42f6845b15c62dcc2c98b188bdb0c6420b8a5714d2296c2c9c48f096a35bc32a445b8812106c35f8411082e18c418e831304ee09542d081d9094a07bc0fe81f90b260084006800f047e035422d85ed07362c922f6c2330f7d116e22d8b3108fe363c1cd838d0a27194c306837288b7129c1af8233099612d42f68acd1612123c23f8d8f073611cc32687070a26116a2f6c4b50632105c66f8d6f0bda123c32ac473036306c428e45ed8822105c1f78ad115662b9c1cd83dd12d1164e006800f0632105c0248adb0bda2b32252c5a103b20c74189827704aa1024208841b082e18c435f800d001e0c64252859306d6168c0f881ed147228a42f6c4b5091a35bc2398d450a39164e2528a170d7e09dc2d085ed099609144748a2c894b1afc01e85a10bda12942d181ed1612051c59544a5863a0c4c13b86bf00762a3c204841b0072132c2d08255048a008411f8411082e129452b8d8f0c9a195c27684a715a912960ec84090632105c0f881ed094a0e6c5348a5314b612d46a2814714e60f4c15684d9876e0a4c4a244a588fe132c0a8884309b2193432986550cae18342c984ed06ee068424e84a501c6075454d82c1155d17b652088e703da050458c45a184ee1afc01085a10bda168c118848119de173c32b865f148200f459c465f848a132c27684a7146200f459245ed863a08fc12285ed11ce132c32f8a1711d3363c32686571aee28c232fc03b151e197c52b48e7948200ec57145ed88fe00841188cef0b9e174c32b86510bda29c4520865f8736020447445ed899613b46c78e648bd317642f445a38b46012401e8a228b4728b401d8ad08b4309dc12286bf0042168454785ed090233bc2e785d30cae17ac13a824501aa29c42658e6509d9168618e831304ee095412286bf047e05540ab8cd30b4203545388c3b0996298c253805509da0e1430a865e8b4301140ab815519a6091401088e7152e16842d18c3b94be0e3453145a182ae055466980770b3e16742d08cc519e617ac13a823314be294c23f848314e6395c5348205096a351254bca71167208cc1cd88e9035206fc1008943129e0b6458c48e782ae0554669805514c62d3c11982750bd2193c6c78b248bdb008420d84110812105c5478a5701aa09d42f682d11cc509de4738a9704ee39746f18a23063a08fc35f8c3b151e055c0a98e710b4217ac72f8e529ceb110471c4e7181aa008420d84110812105c731c07300aa2b5272eca2303b22b2c0fe81d3096a2b6a13bca9711ce) (q (ReplayFast.packedGroup 6 0x2cd402d8007063a0c4c18c80b507562b140328a3d16960e3c5b78b63170e0dfc6af8aab170a164c56f8241055a0a4c1298247151e24d22c9c37f170e0c742c9823f1b81164e18e8319041e08fc1558d3687570eac02d807f020602d41bb806f00b50eae1d58209166a164c067845b14d9164e05a837715fe0c74189825303c6091c3d3437784ee082459a805b009a01ac0338a8d169628f41c78b6f16c62e1c24684b506fe357c5368aab170a008c06784c9040a322456f427780b6164c5a5835f00da2b140358a8d04ee28f41bb8209166a01340a9845b14da008c0678c77010a1e6434d87ad0b3e07142c581050fc9164e13b8a3d04122cd402d8593151a01a422d8ac514da008c2da459395fe09dc51e837704122cd45a584af08b629b401180cf1a050dde1d581fd16de082459a805b000e2e1c0ec831d047e07bc6e88ade8413016c026800706ee164c0358067151a28f406985db03fa07bc0fc8b6f15be2c5c247820918fd176e02d859300ce28f4014806b151a034c5a58377009a01dc2ce8cf31aea2e042ed84a11cd5176e02d8593169601ac546837700ce301451e459386ee016c0268aff04ee28f401481e3169612bc2c985b595fe28f45a58b6303c601340a28d61162d164e5628069151a034c739862e86ef09dc1bb8a3c80b70e5402d445b8086347a1cac31d02a2055c0558041047a02ba1c4c151015d09d601b8082841300a464282a115562e14683848280f707fc03d41bb853e0f4a0d0c47703d6130a0cdc433066a15ca0c4cc9306a5061e0f181fd15f5056e17c835a81cf0d440c240a38bd209d2016c09300ea0134003831d142e00b450c806b01ce061c11f8a3d0466028c512831d0626290412a824902b607640a541878bb6039a0a5c2491b1a355a073c075005a28640358a250126285c07382490d39039e50c806b1472039c10c8a1901ce01ac51281e5009a28c425781bb0bbe17ac0a58a3d0bba17642d08a23092a001c0c3822b05f606da0c3ca1900d628940f2804d146212bc72c40e780d628940f2804d146212bc0dd85df0bd6052c51e800701ce09d2016c02d146105b616481e1056623d20aec67d01d1056e6e88acb11bd052e1198274805b056c0c4814b0496290451a835f142e02140498075000e0c7418c802d0402081451c815d093611d41c08d5f047e0f2415581b682bb28b4329845b0b2628f2016c07500da287c50b804d144600b450d813f0a0a086a016c02d045e061c0ec80d90b0e173c2d0819b14720824514415b8296092c5208a35142e024c0ae8a1700ea001c18e831908ea04ec6af823f147a286c52282331b82288c15681a10ca9052e03a8093142e28d40c4806d143e052c0e4804d02b5057651685010a0a28f451c865308b5039e11580e682b70d7c04281530276286c06c802b017616b42d7858b0c261164341869502120e220a5c075031201b450f8a3506be285c0428a150126013409d8a1b01b200ac2c7814b02a2054c0c5818d0d861c7436b815b02ba1104226816d0bee18ca0c4ca35016a01d4098806e81cf08bc70c8a2281270e5404980d101a6285a049c39500ea024c50b8a5100d601a45318a5914aa078c0738a5b1b6617842f185f505a2299c0738a5b009a05440a9818502760d445298d7f004a0a4403c8a73071a357c52f40e7828a299a04ac0250272294a049c39501aa28641ca80d500ea01ac512818914620d7c0348a1f009a0c740a883130632054c51a813b0bda05140c28a1b14520b241a880d9005607841598db30c7617742f08a490b6a162c2fa8093012a0ba4073883f05220ed411f8d6d14891a761d28a408bcf142c11f439580ea018c0a18a6701a22a1a03ac05b00ea179c01e80810729197e5958b5f07162d0a2f3c05b0a161b140ab81550cbe007c02d8075007a0e542f385010a1a1a7410186ff045e2ba237fc1510d823984384469d863a05441898255167e29ec36386ff01421c6a2f3c6c502ae055432f801f00b601d401e839503b2106c18e8411062608ac11d82030d3a179c5928aef09420184421803d15de0e9465d8a808d3b2bec5a384af00c21a741d28cbb15111a7620d831d08220c4c42145e7863a0c4c34e8255167e29ec38b838b15e62a0c5a78d4d0bce397a34ec3a50d3a0e2c5798a830946377a34ec15502a2055c364874b01361a72362c0750286299a32fc05b063a0544189818f032208ec280850d04aa2cfc53d86ff0d8a1c640508a76807b124c01e837c872b197c18e807511ce00ec11d88e90072050c5518417081200e41e8803b072a08bc533439582a20c64475882b01c60e5447048e98076050c56b465f80ea239c01d865f03f607c40a08acc91cf020c03a465f8cbe01d40a18b5e9087095459f83a68e0f13ec12a460f85f6084a2edc5091499168e03b8d0b1aad127e02985db1aad065e0c7801e80eb127c32f8a3914d2183c02d831d02aa0c4c0ab8b470b4609540c8819716e62d1c2538a3901aa008c598838d00e91afe0fc8b1280eb015403a45a3893e197c51c860f16e629a40ab81530d7e06443838b31071a168c0668a888e0f29a402d815502ae065e1b2849319a6007c0238707032e2d7a383caa715b6015406a802319122dda35fc60f093e197c5b984a71472015453480d500460c740aa815715f6078c12481bb0bc60b4403b838d1662) (ReplayFast.packedGroup 6 0x9bc4bb4a7b832a286a53cc239140929de08c851c857f024415f4a738ce616fc2198373196615ca3b4c11514e6054407987690eda09c434a893109ba13840d184fd14eb0c3c1534a7386522234219869509aa15cc50286790b2e08e2538c6730b7e10cc2d783730ae60c5c6f84a6d8ad6088c190411584d2268a087c115021d29a6031808294cf209405b8858944b031c5124a6387e20eb42a04a5f886615ca52dc34102e929660648d9694af055413f8c9c94ab10cc19a8a510299294e0d680f7055d294665a8c96949b06b46904a459a5a001c695467d846e19f2520c537055528f607780fb003d28d608b851c94630abc2f483d4945b0c5c14d823a944b030c00f4a23862e0c7405e4a1f86ce0e9a269c39709a5286e13f801e9433257c131898e853f0ccc219829f0d35285e4af82fb12d12856097851c92d309b448e494586260ab24a1c51f055924d612a893504b102f665780bd064124f6134826f127924d603581d491db09c413788ec91fb263c133891c91d333a46968ca491cf0a04190424184820ab2421c12f1b691f9602183808e3b09c413488fc8e3702341144297847a0a5c190470981fe05a237fcc9701be147c1ea46d784de251a362c34b06411b0e0d183ab054d1afe084844302e51a760d5821a8d3710cc71b469584e209a41378931134625dc0d186628d0706ac2394241862e090233ec165054d13ce27984f708e519d60d1821a8ccb06bc331c21f0479197e27a84f908e519561388930893f078c24f41a189460682329c49706f1193621f8ca08c7701546f4462f80fe38aa316c3ad1c4d18ae0f88d9c80b301646bd46138662175a1b9c33506e5149e2158526890700cc241455187c61542306c48f18fd17de0f28d4c8bdb129c12586648a3b112428e40bb892a02ea2f4c0491b81179621c857c8bb7012469b45d7886239422dac43106a6329c72840fd81fa05a22d7c335086616fc339814d1bee325a2d6c0f90a660aaa2d1c1bf0c95164e2168e36847310c411c451d869a032c0bd44fd895a11cc2b482811939136613f8086895b070c27c8cb8894b0a9c242c5090755116e21f867488b304946d743e187c205ca0aec0850056057220dc34917450fa608b834b05910eae18b8389834608f2043c25504b2021c6fa437f865237721b9c43302c50afe0b1829f8b8e19ec2b9425180d634a211cc09b02c5082615380ef1a3902ee0208239036d016e24884a4805b05540ab80ba80430a7c0108a35005a0a7c10480750126094402d82bf00fe1eb215fc03d0cbd0946104807500b613f412842098412347a151c12d07d10a7e306805a826b018409a4277806a121c67742518836104403183a68043016c2858020846b005c68b4187809a35242eb4135895e1792026c4871bb5008602d804d004236b426c8021009a016c6d68b31071a2d1a05dc18f0082007a010c021009a016c0a88157168e02ec56d8239008202c205dc05501762cc4014802d02a2121c68f803f154e04d40698a89074a02bc5b9822b094e08d46774135890e0154014802d00b601dc6df859f0b3a2c4c66285d919e60dd4241819f076a2ddc5af828b092214f428a8b7b0c5604d456040bb9b5a016a04ac4a30985008602680bb012a0084014802700b605440ab80b1047211d456840959a3e0e240208007005a106c2088409082e08ac0c385d90c522b5404a80d3074a29e20c3c1870b3e184403b80d31b360e94541418782ae054c02a8053009e2bcc5418251019902ee026802d02a202ec02a84a1030e347c0578021008208ac57182350c51061e250802d02a2061c68f80af0042010c020822b15a211f47334187894201540168d591b2902ee0168151169e347c22d80af00420104592822b15a636546688628812b00b4736404d805a016c03a8093000e01340c3806b012a09dc14f8a59004601dc168864908ea02ea14fc02d00ea061c035809500b609dc14f8069009a024c25183730c9a008c0128a6314aa0afc5388a530b4e198c23c8a5b054629ca1b9c075009a024c01680770b3a16646de824900ea0134251809300d22b1c5b38663028a2c6214fc075009a024c5348afb16e6008c2d1427780ea001c14f837304ee2d1a1b9c38f06e50afe5348a5514b229d41c7862c812b016c27f8075030e01a4035804d01262d6c15f802314d2295452c838f0942198c04a8a5a857f024c03a818700d6016c27f8b5b000e0afc13b84ad15f50dce1c8867116490afe250838f012600b4681429f80ea001c13b8b4714c60e44280837284ef0e3c1c684751661061e66e850100b502ee57d8b011b2a2bba016c05b03b2142c0168277062601d40c3806b017509de0fe81ef15b502ee016841b082202ec1d3402d8a1609dc0ec802d14720c4c0f88a228177133c28581d90632105c0c384b906ee0afc0fe81ef168e2a245608adb06be01540698495062601d45348017000e008c0428d0f036a0a7c1508aa70a3a03646d18245017616b42d7858b0c2611646f4867116610dde0fe86be8627010424a8239036509de0a1820902822c3c13b80671a3e01d213bc1e115ed0826003803700e9016e02d800704122cd413b837715fe0c4c546806300d22d2c51e8ac5071e2dbc5b18b87091a0dfc6af8a6d07022aac5c2859300460ed406c8adf03be12141498d5486270ddc57f82770412)))) (q (q (ReplayFast.packedGroup 6 0x2c4e18982ae95ef059458c4acd8022001c0564a17803a003c05449f78a6610d42c049e7826e24ba077caf7068a03bc2c1815a925f06cc01d82a68cab07a45d74575891e122c1574123819615d2077c92f024603bc32a8a16925f0be4091c123087917c62f883528ecf089404747618326064412a41238306048a367c70901fe2c620d9c2a7160206ca34ac1c304ad09362b58d6a8247048c32a824d10e10a7e13e8694849b03bc32a895f13ee1a6c2e3867b0c4a279a091c123159a09b45098af7068a0d6c13e8af7068a2d8c28f82ab025204dc07c8e4316cd048e57b8acd049a13ec091424d81322232091cacd04da2d7c57b834506b62d4c5a781231262284c367888d053e08c4126834504aa155c2aa8bd5040a2f7a367caf7068a0d6c1368931111a1b3c126c317049a0aac09b850f04311b3e0498af7068a239c12a81c30a9a2f8414f823117ae08142ad8bf282470d14091825904ae393418b82ab01be03dc07680f90d9e1d9c708892e8d9f2d9c0e0801f0d9e2c4c3b04b678a4224a25b1ca5111192d7e566851f169d239e2b488e696b700fc02082ae96a703bc0574b4f911a29445094b3584b2094c25c81d4966316fc71b4a8f8a2a32dc29b40fb81f62a3a592c2ab160233b429b4b199602346c1534b01854e12641554a1987320e9a1dcc6190c420e741fe83b88d8b09f4362493d927a2862341c0ff1a5e0abc140868295ff085410d8067199d2a3607b8a8c95f7326464b4af7959a098c4d14adf8976153256ac5b301d12946528869a959b03bc4bb42098b8e0822557c40107a129e620a840707a129ce0d18e3094cf138c3314a3983460bec0798aae9453329c1a94a0b8a8a0ea41f0c44307c1263e69680071a4123f6031806704a523a62248ca28237046c70740ef81de10f2412c317053a08f238ec71d11f903be077882505ee068c2c184e31bc20d6a412c2f91049219e0d68ad0904b03bc5928743868a160c1ad473f835a2bea38fc53109ca15ea242c335047103be242865501de0d144fc46df83f207f40f18c2a8aeb13ec12b44858caa12144fc456f866a326a242c0ef06aa03bc1a1848506220c3c59281a3194a0a9c6b98011199e04dc25a821a890b03bc18784851649137670684a589a611ca242c1a315be084a077c0ef087b19544fc41f185021532077c2f901dd05be5e681f1174903be24280ef142605bc598819103061b3c10f81a3047a135401084dc82df1214077816f03960644270876d15ee15a42b5847286ef0ddc51c81fb145105be24280ef0306060410f8a1309f619a449a80b50976236c4ed888d067e0cd42158a790b96171c0b781750cf6040c084843d1bae283c6a98a0a890b03bc27d8cb888570cd453942bf84fa0b22077c655057e263c1338655057e03bc17d891c857f0be407742098cf615d20e2c0ab047503be32a80ef0e861cfc21588fd0346121413e81c5038e0a9c10482bf0309082607d8208857f09f40a98a6d1bf6068c32a873f0e860afc08b821b166a0b32242c65501de10ac47e81a30e7e1d0c242818502b203cc47482a704360a041d584b51c19121632a80ef085623f40d182bf160110ae32a80ef0e7e1d0c21581a304262b3415f818500fe08260d18208857f068c32a8a13026e05f415382bf10e110ae32a80ef11f9059e5128db481df284c1ad84a5164a068c5988181090a09f40e28dfb054e147c412815115fe059407f816701de3294121831f1a3a13546b6871f0dbe328c3b082cd016e10f4215810302e217242b7482584fa0a9c367812901ee03e407682cd1a3a35b411e448583460d6c474821b096a333c035806d104a121415381650a12090a242c1a311d2121410d48258346299c412886715aa37ec1538b19027603e429b8515169d2b560038011062e02ac65248e98346064456a8067159a333c474846916a6082656d8ca5062e08225a9ca67104a219c0968143169f0fac444810917f12c0610d84b51602333a5a5ca2b03f628ea5a3c401080a0e9a5a1cce7074d2cfe25d82cc960301ac5804b398a6e0aa2252c35b164a068c10984a504292cd628a848b08e52cc60d18335057e37ec153851f01be325c65a8c9a857f10cc19a83170756329426a82be894b068c09b84a4965733a4696823e964b268c1338930959b068c01c803715992c660d7848b0551074e25d806b03a52c5e259854c96270cd464d85c71c152c3e031808300120332584cc2d175e07cc60c4b0180da36d257fc1ad01f60a9a56dc0a715b529c619a8a7095f700dc11d4af7993e2bce010809315df13541ca4ae980d233a2573c4b504a92b8e12c82530972019c0ea4adf826e0a9a56dc165014a286c15344fd868a13ec66544dd89c2137427e4ad78436085456ac0671a512b4e10f8aba8ccb0d3464e44e189c2199255dc34d15752b46053823a959b3294565c317054d1c2621b8708958f01b46d24ac5865215c2557caaf054d2a6e0e184c51536095a560c21f09c61604150823c957713ec6664ab382521472557c4e307552aae07c82ae954f068c1214aa38b022a5c7244a9b9a8e086254bc22709a515e62bc8ca31c912a3e0d482a6951b06a41574695837e0fa232ac6551502284c27186949513349c1d580f7054d1da619382388cab1da417d8654950f29dc0c24a83825a393a26cc30f062e13623b4c7691503) (q (ReplayFast.packedGroup 6 0xece1d98d5895471de4130877a909f213c42082691075213e1378263109d2a6e17d80f302fa10e40b48d2b148a2a6c007800d151a15dc5514bef8b0a060c6d384530c6a16fc3398cf71c822fba6d3c78b100a1f1c6d1c6131abf16fc68ec63508a533de2c2818315b721244b6c8830c4a223a475c4531cea18d444e85af102916c605a896d0b06035c68e40bf9c3602fc6f240d781e605f421c81690122035c6af8cf681af114c31c85b101ae367448f8adb04de10844754d9d84e209b403889569abf108c21087fe92db02d42c28181030627fc22986350b7e19cc2eb8d5f107238dc4b6848511dd357e136884917df25b4242897892db25b46eb89668baf357c73a8301100a1f1c2eb878a97db27fc2358d7e8533159c0a8843906420a642c04bdb823e0afa2c6c67106f2163424b82ae8cbb2eac06a8bef17d62fb45f28bdb08ee0e4432e4bb5976a07e40fd8bc2976b2ed40fe8c4083c307ec0f04d1f8916123c1544bc583c607f461a4bab97562f145df8bbb1a3e2f0a6cbc2f70b093646212842113dd363643a89eb01361fea2fdc5fb0c01361e3e387d51b0709843fd487b884e108c210887a8483012412042df8c6a18dc2ca856305be27742d788689aff240447b889e9af7327c167806b165535ce13f812699ef1e8c67487fa976f1e8c40987c7100a110467b4bad9c921602499c7b5107224cc52888f0974f002c6b946df830a05e46698caf0f5511ae36f81e103ca07ec5d341e18dbe2eb40f08bb688bf117c2354d778872138c69581689ae701246c481269adb05442c28553087210726b5c1d707c9357e6af878e9a8b063c6a24d618ce20aba6afc7750c261e6a37ec09b102d166e220859b02e1012e0d4804a8d1f1bf434782610d151bf613782690df9356613f8dd2836311740d84d55848608f4693831716bd0f3e33883ce9a9b2d7c0554d498a6a0aa2440c425084e108c4404c0f8f1e09ac5ee43af8a5a0eba4c5c4250846200a48cc5e9079f0f4415283ce8013002400380cc8f9b0f1460747ad8f5a1f34138826713151f363f782650f991eb63d688f904d22462442c425084e10844424d458322084a69ec49306f11f9624987e4964b04ec0a28b24917f22fc17382dd112934de2208cc89a5f2a9c0d18663131d347e23d8e5a9a3b0614065825e99ef135c67b4d1b888234662cd81729a2f341c685c09d0132207a683c79b01421dd2534c03b14d1334e0bb81488f5703dc0768a248483010c02382408f231e443d5406980d201ac15f4adb99d209c4562c26f1121286e2128ac4832f029450d830f054e03740cb4a1b814a05446578a1b046e2b6a2a0c4370e1203fc2a08ccd87a214d46c14c9b84c626324f4c425084627a23fac7e319361fd250dc151126f32bc50d832091670b743d447ab914e24dc459425f8f4a1eac666825e8f4b334c3d24d0388ce117429b4b39831e065459c4d0180d2018c0a44ca98982158a307c1a30c1d2ce623884631671310e45588af0f9622861bf832919511e463c888a104d21e3a3c8c26104de1e425eec897114e09b43cb493784c61e5a47bc3411ce922fe44b82df117d1f2e16e88a484bf097c472449f9852310c61e8bdd176a00bc06a849e8f571f2c47b826d126d097e12f82630f5527fe2128423084227fa333c4530cce18da676c32506a62dcc137833d0f2933461388cd099d3110419e8e3899bf104c1d3414b83c6052a5fdcbfb01a62ed266ec2ab0a2a29065808a408f4f187c22947a58f4a1edc13587a699a709bc134827111bd334619283290f890f7e21f83de8f4b098413287a4999b099c12f87bc994311bc230853c94bf0cf446d4a09886a33942be451b866a16fc339837314be024428d49c38a4a0a5215ec321057a094a4ddc4990a71247648e8a091385247629189ba8c5b10dc31641878052061a2e8c0790ba233ba16bcca1199a11ca16ac2d71226241c16a891c95a3069456840138032004c0664ccd846a007406642f385e60d6a665c2fb0352020410942bb867e0aea5d7c4350afd04460888bae81fb10dc05380fc937714844dd46778cee385c2bd4cc7865215ca65dc4371af132de0df8122996706fc17a83e8994f069c10a4295865a0a542164ca1803600540664c9b8a8a157a504c5251411146e26a82428513146c1d9828896ef040c5bb4c9385aa2dca646c4e316ce15ea644cc89135a0b744d34c8985c60b644e54c85850a0b2a63fc1bf069232e2143c569050e0c8263bc019001602aa62fc3a50a2130ee1d683f107cd30ae2168cb50a4d306608b8db4980b063c0c88214852b038c14a4bf9806e02aa5fac2e306a52fce19c89da970f08545c3821897c30bf41ad42f186860bc41ad4bdf8a2a39142a64bd597aa106a5ebc2fd0b812f5618b85a295072a0c2d14baf8506168a5d1c0b508352e1e01d8e2e970b07241294b81891e06d22e4c5c90c092dde2228d52885b0cb421680e302992dce19c83528d7f0cfc35f4b6f8a4629422e6c5bf029907de0fb8c4885c301246e242bb8212110c15d85cd02e50b6e245853885af0b5c4d382e113950b5e16b82db135917061a2835a852b170414a420988660cd4104837296cf08fc11e8b63808237625afc041007e0a9a5a9c9db0a8a283a589c53301f22c4c4fb44d98cbe13625a7c27d087b0bbc57b429f85f60a7a077c0ef0879) (ReplayFast.packedGroup 6 0x97c64f8bb508a618cc64882c507ea108c0b9889a858b1ed468d88bf17f5097e1a782c504bd1346044850d0a1e02cc1ac818505f616140f084390b022b043298814893f11141f340c7823a287c5a14089818e02cc02e80890a0e14344fb80f9029216140c1849f075a2d1c3e683d2893f2d1c20583d307a214d41be8007174d102e2058cde8113141c04443a19b4616bc4014089818e143428780b300ba02240c2887b0b060d5c24f8445143e0e8406f80af176a13443fa829b04361ed21d0c149023a1f340578075055e0aac18b831b011e24dc0d4868708d60e8224fc49f0f9b147c05784d10f5b2edc3c5449f90f602bc24f87ad04361f3406f829b0feb02bc26884530f1618d42d785bf0f8a200c050815e8f9b0524155806d04fa35ca3d6c0af0e372ed41d0468782920aac036831704fa2cd40e7449f88d608641d0c4d10f6902262c6818301e6154c2c28149087216040b485310a562b341d08089024e11141d3841319c20f94020866d0436127a044c15104fa2d3c07d8219015a0b140448b888b63110471d43c581e60f12252c1950949137666683d289a31a1c5cd80d517a1129618b82810949031e1ac871b06b2137427d84ff016616140c2843901e605a426880c689bb02cc02e850d0a1e0d642c282fb030a04bc21c80f305de16040b4851f0ca62b3416984530c6e18fc2ca8589093e35bc1f584dd11e233b448f44dd89ba1f1c13587f489bb09c46ce826d12b62eec4ab836d12b1127e12b825e8893108c21089228167141c059437b83f62ec41c58bb284bf2b143d6424184820dea111c47304461372059c05d04be127c2248145074e0e6428685b103c20fcc0be80b302f2370a24fc18100ba112450f825f0b0a138c3e683a7073205f424f8179048520563d68a250f65127e0c781ad093d1f3612f858509c6017422483a7080a1604150823d0622210a3d9cbbb177e2f0a12fc18104bd1e365ce80d1172d097e12f871b8b0a1b7e28689f68d8b35841eb468781a2034c5ca425f8a1a097a333c331029918c613189628b6b09a42cdc26f127d15e6477826f0f650f0e13582710f8d0e8e1a58c1884bf060412f43979c6e25b212fc25f0746143c10c8d450a0e11240a9805d0b0a154c2bc83a707e610141cb8119078612ec6d24579843606a46a28449143e0e9c24fc4050732160408782a50291097e0c0850f0746127c1f98a7704bd127e02e817d04be0d340598bb50f6a127c72388e51c7e20ca24fc26f11e10f1657b816887470d6417d83a2878715e42c043a3942a097a1d0c019001602b20bbc18f17b9033611e8a4d047d023621c858080bb141c02e808d0a1a033406181e10ccd033604681770a1e19d4286805d03c216d4595806b08d60afc05a8d7e817f01ac05f408d8b6a05dc02e83a30a1a143c1d089f7016a161404680c9068a03342968183015e01d41e1813107e21f3424f831b0c960b340e5854a878703e405780751102033429685350a3e02d40a481030b36127c07c827d15060a9c0d985e9001e29e405e81cb08d620543c6889d14a2224215fc42508462492066c0b50e361c24066408d948a1c244fb8585016a0d5c06685350a5a023409883c3078a127c318827d057e2cfc16b408d801214d41be80f913ee291438480b514f2023424f40cd81f20aac13e849e811b09f403480cd02ae02341904667830616122ebc31704fa24d224fc4530c6a16fc339849e8b6b017428689f70b6306042c24179815606b46f58b5e82ef01740bc8176893f220456d85d71c6e22c473a833f12a905de1ac8185028a05dc2c2443b84da099c49f43af85020eba156c1530d890a6619885b482f301741ac81790b0a078627189f682f30d6406582fb04bd05de38480ff13ee14cc6bb804307a9036e5a581f903fa2c5202ec05d0b0627fc2d880b506b2163406d818308760e8c286850f0742030c6978b2b131e01ac11f8317063a2c9424f81e11afd036e0c0805c818f0bbc1a782988187031410f8cad047a0104055405d8b621614271855300ba06140a880f3087216040b48825014e030c1f98145026211141d9867d054e328c2698321031e2964724834f0a9235ea061c5b100ba06140798585087205a405384e30b0220940a88553018605241538d01031e2cac1d183a1194635b406d8a58818701740c285b10b0a10e42718581104a14ac298851f02a20b4c17d82ef15820d3c70d8b2b14da08d428784bd0a86199a02ec5b10b0a138c2a981530892030c063817d02f205dc02e83f30276051432e8cf70156349c2308469055a2a9c6e382be8cbb06b45298825054d0ab61b4846f08d215341f7405d8aa616c40a9817702fa031c2c284e3055a163466986df01ee353c23084691a4e2a9c2878dc700ba19742358686855b154c2d8815302f232bc0bb80cb0b0a138c17d82ef02720a5c70d850f05592eae1938162855b032c3d682ad0a620de4562cbab144b2b1462a838d18c50ab602e83170b020ab42018bcf035a08dc06e8bab0cba28945e2868697bb064c11e4bbf87162efa562c38f072231424f1c4230842278a4cac4230842265254dcbdd153609c46074a9b958a1e3238dcb5b1a5516c65f785830b622a6c0c28179018e032c0a9856705f6143c10c821b035233dc234846d199e1c6c6884cf7830a054c0bc8caf02ee1eac36f816707e6))) (q (ReplayFast.packedGroup 6 0x36c459340958c06076404a420f8ad2159c49241a183b2014c6ab87ad0bee0684321820f08ae0e9454244578f5a014c6c981a0841f36c45a841a183b2014c6ab86c500921eb415a820f0342115c25b84751705115e0d085f7126a24cc2808456926b12f436249338aaa1b142b48567097a0e945498925854226ea46fc3590aa51eb646f82b5041e2bf40ec8b491b7634143d68b7491bf0ad4107807d117f19c434347f5981a11d411f42b580fa0ad410c47ad874a2a2a257c5690a9615341ed82b1095d0ad6262818f091e22fc46f87f500fa15ac2b486c508e60ad4266c50f16b90ad615a838d0ea112be68684d0856b07642b48af1095e0ad459e854b0a9a0f6c1f182b10f5a359c6ad84cc856b2bc418a831b0a860ad4165873c917f22fc03e88f71475248e1f1854a91ef143c52748ef8ab62da224dc49b0ad2159c44d48eb8ace155409a8b1d078e340a46fc8df16161b1445f84c51629237e03e821900fa28ac586838d15da076446f8dbb1635237e2818b22917f01f425f821891370f1c29b489187223542421c38f07222c9a3fac07d043213143fa482596820e3452747f5831e0c6c18a82c900fa086424787670ad615a4362847306360c5416487510fea20945258b59071a2cf2412c73d056a0ae455b47f5944e2bd41c68af08f5b28dc5a2838d165d1d9e2b48b1680fb0764101820d00fa1d9c09687ad0fea0c6c18a82c9102b103c20a83e70a9d1fd63fa8bcf06360c5416483f10a9d1fd63b0831b062a0b243fa838b15722bc458585690ace156c2a6854f167611741ed85370cde0f2c54f47f58ec20c6c18a82c90ad2159c5868af5157a153c1ed866f1542156c2a68b5508ba1f361e585368f5b1d9c10681430dbd1e96591855917251b7e36f8b108f1b2d141c58b2e8ecf084438dc14316c101f61088203041a1c6c0ec807d0b322c5457e8767025a2b0a3b3c3d916911c6e03e8cf30b3208340ec812d0e361d9c68a8abc8ecf128c0de8d1516191c6e101812d00fa33cc55a876115ea017c1c24479961a018457641358ab22c4203ec643041a080c10881d908f22c5457e8b4900fa084410181d9041a190c23c8afd169204d41088b7d1692080c57e81d90ad209245ba8d25056232c2362c56b0ad2063c1b2849b08e511e623c86c50ec21c6c5868aed074a341453f47618942128c57a471b8c7a350459b84ff16811b162b58569031e0d9424d8473096e1b145888b2119f6155458e46c58ab61b1436fc55916d51b1667d8559171d11e623c8b0d16a236542ad8b2716aa33ec5a24479894211e458d863d170614345c644798942365426184790d8a36ec57846c59b762c1467d8af88d3b1a745428a7d0b4e2a4234eccf30b3217dc5818d7515e91a1e5a48b33071a28ea301c47b08f22cea0edc4af03b6016430182768cfb019c01d82030105194e16e8b728ba300a423f83748b8b08c40f785d08b1b0a845b14571805207fc2508d4b1a81136626c8c6a8a270e9463d41dd9612079c0ee8ba489b32f1c1c68c5a89a312bc689402f873600bc2898d8e898308c413b44a5988e308c0f98bc6887710cc2258cc1192d0fce13e82ef1bcd0f3e14084d8878b109c3c543b386462fd21d0c43f089d044617a8110872f0bec5464395818a1d9a18ec31d1bde0082043c761010d097e193825e850f0554143437b866615c21a7c33102c50b7e220889e858b06b4153425f9452058a11ac0ed07650746220843f11b100662838018832f02dc47b40d788821e8a063ccb50c4902ce2df85af06e60c5c2e24089867a33d202ec6131009006600c813b028a143c02e80890cea086c0d480b30306161421c81690dbe338412d83f28167022428780b30032051410d82190d3a19d4098813b00ba06142c180c70a1a0fcc2228a1f1b4a337425d84a4818f2d1c20586c508a60a740e8863481130064098813b01660514287805d0a1a114c3198635192202242c183570306031c1f881970cd2197406b846b0f6a227c220890103e302dc52d40d79aaa19c40d784530c6a2d1c20583d70a3e14b441280d7097637940e78011015607c43c585af102507c644081f1119a227c03884c10f1907c622981f1120202dc1a088ea83e3099c4c9807106f60b7a0cbcb4708161b1428f819704b20c5c0e8c1d10f160e843e341d1910219cc2df839712de25e42428848832f24cc21d87ac81af152c6f281d503a22a5c11a40c78112060c2c1850d003204c409d80b3028a143c02e83f3167211141d98a1f01ae031c32e83a700de339a06bc44508160fbc66e84bb04fa07c2063c88108a618d433985bf08d6095c3da889f17da0e5c05b88de811300642868131027602cc0a2850f00ba06142c2855313ee10e41f981690b021114298852b143e102c1f7808902ee029c1118197097601ba044c1850872160429889f7078a035c1878317094a096425d846b018e02243da40c78f4a225a044c0b71201006604480b300ba141c286850f09a219d412f858306ae0b14440801901be114c31a85bf176a1c6c048834e803335545a3840b079e06b40bb8149003211141d980c68033355433a871b072a05e411b80110032239c093827d14810d3e0af8838858b060c12fc50f011213442868507016601740c28ded168e102c2a0858d030a03cc0b48149020619d42c285530b02209433e8321066e) (q (ReplayFast.packedGroup 6 0x5ec0008b3b0376050c52341bb894218ea000ccf3026a01e4024818f093206ec0008b3d19e615ac2b486ed08e612ec68a8af08003126403c85690ace14dc1da83750002366a0a3c14702f72da424c817a828f128409f8079028e130c0ddc049184e1264250813f026a01e42b4856703762c845858a9d006614dc1da83750c0e33cc0f48551056a2adc1ed805f070d07a62508079062a0c6c23c8aed070e07ac1ed8a2b0267153c09982c8837707fc0f481bb0286289a0ddc4990ad2159c0a18a4b034314dc1f882b4828f01e46d48b1c827f04d403e80790376083c09f8b79171e12843018205160a06843218147098506861028b0500c212842cc8cf3070e0f6c2a782b11ace051e0f58147148d04fe09a813f11be2e4a09fc1bb00fa01e40d08247027e2aa2123c2a516650686102807909420684578813f15320edc6b281fd028e289a102c56909760b042a641a191be06e41078603094201e409f820509a20f6c2a782b10832359c0f5848f093606846628645028e091a24dc147145d123e0a38a1c840b081430844198bba08166628204854b120c3038cf3054a12ec68a8afc854b15a42a5854d07b60b042688afc848f091c26141bb826a01e40248569081e10545978b6b041e2da41528aa5037611742a58d230a990a962b48415081e19b457c8609090504d609a814500fa2d8409a82a5146e01e402481fd124104d603e8419026a2d8220cc049083201e44904475962a150c20783150636105456183ef059a0f7415b8910883301f41c2c14301b50b8623d80790a0e036c58d85a70cfa2bb2152cce30aaa2da2123ca4f03d62c1a102cb911682068455841bb808a13c2095c12b158505ee02485690ace309c53c853680fb01f40bd8049091e141403c856b063e15a418a818f0a1e06ec3768473096a09540b68b068377143c0dd84b503c62c1a0ddc48f009213220bdc5050a1e2e320b6c24911f101f647b80490832103c2828a69074d01e603c807d0ce205b4287882482db133403e409582620fba03ec07d00f222fa03ec07900920c6c03d82e1179e03e404a838f00fa2d1204ac0f900f60c6c51b807d878e0514155407b908628cc1c58a2e80f3012401d807900f62e04170807d16921e340338065157a2bd40318a850832103c18a831b028e05ec586407d809201ec170803b170201e4031806500ce01f459981430f1901f618a831f04a60e2c03e407b80f2018c20780170ad610642b4818f00f602545a4848f02da11ca04ac07900ca2af40338af500c62a140248419081e0c5418d817b161a051c04a417b82f60b4c0f482b305921ea444a80b711ea13ec1d3407b80f20a2c18a806300ca019c024831f063601ec1c5820505a60b2412381e903760f6415985e10f5217d412982e904d223d20ddc31b157e06ec55c424786362be457881bb827a06ea102c31b012a051c09e8b0b037733ec1554095880e10543c68b11179e338c0dd407b80f2018c207806500ce012420c807b012a05b625883a6812b0c5418f825300fb2a2c57e824702822b0c57e8315063605b458a407b80f2005c2b58569031e11cc247871a80f3012401d808280ef2cdc2868b40809301e403b8095040a01f45198b4907222d140248b2680f30e141528095040a01dc5a48201161a01e40ec845716a201ec6ca44578a0e2d721f6c12915410e1603b8095040a2d241008b0d00fa0e1433a85690ace156c4dd8b54870b01dc03c80d514ca01040698d2b15090e0e0288890858723bc58842a5854a01dc59342a580ee025410082050d8a12ec5868b490ab22d6203dc64905a201ea03cc07700fa28ca03bc07d00ee28dc03c8095040a01f403b8a3b0942080451582a50c2a192431e8a3f0a1a293a152c07d00ee0a940988a20854b01e404a820500fa01dc51d805f1b35012604a82010636012203cc095040a01f403b8a3b04020c6c1c58a2f146e01260248bce80ef0254100820500fa0c6c03b80790d0e2f3c5b08049878e0f24155804880f30254102807700aa0a9416186170b4a01e40118c0d14d50b0e15286c5093a35c2152c095040a01dc02a8b3300520a9403cc1d900f10a9602a859d19e60a942558b7c854b015415a83db070502ee6c5807880ef025403b86c5097602ec2ad855916d6126c5c740bb812a01dc36284bb040223ac5904077871e128402a80950402076416180bb16162c7415281a903463504014864905a201dc06a80d314ba34ac53f40bb81760e3c02a8570854b15a42b389ba81770b0c59d838f094201540ec83850c2e18542d2864900f2321c31e802514c22cdc54f82a501750b0e04a82010586156c58542c383b20e3c250805518950ad62b48cfe812b01f40ec87ad012a289c3388af107221d846a08645198a02543d6807d144e19c45788391056a083c582848315f204fc54c41a18716120a04ac1a10c86166403e82b5012a1eb40ec820f148e155452583ed05620b0c69f8a2087db15a46588a331b9a290a0d0c07d056a02542b381a1145e293c6cb8048834301f404a87ad094606841c58a32834307646a040958f5a02540d0838f00a60fb20d0c67103410e965aa855516b1068604a85e305a2014c3d681d911222c9a04ac7ad012a0e441c78671164d01262ed8049063e1fd204ac2b50ad2159c49281d900a61eb40d080950c920b4444881a10c86) (ReplayFast.packedGroup 6 0x38cc0f480b10daa06dc38980a117ee08c45ec41d383ca38cc0e9424b8f4e18020bfc7490daa05fc3734247977a091c5e042498492092c64185571891092e2aa855b189d09266268c8b0ab23202123c38b179901ee03d8686846738ec3094215866208cc0b140bb81761dca108c4410dcd083e000831f0479025604a83e4841b109c21086cc840f113430d8638840b1ac4720870c83d306e42718baf1941076e0ed86ba80ef0d940a18137005e0f5403b41e5884a108c3ac41db80521b820e9c42708461b2a0deca7506b506ee34f870504c61c5a0dcc4e30af506d6230846f0a7214f40d0c435033b160c6f9419b8b0605820c6cc991cdd062e335856282f70bac6dc414b84f60b642a282ba826b0eac6fd413384fa0bac15540e98c6a19cc29340bb80521b52051c00115c22dc45c1862b14dd01863a780290d91016637380b70e4d013634080290d6100c61a28cb8805f01640a58133005e0844611804d0146018402c814b01d207641b28c5b18f2130401885cf180616646ab851281470164099814b005e082c61b40598a1e00ba018c23103b500be074804d029607640998365031a00c462a8c0118e211fc051850718e6129c265824b0bda02ec09a8659186a0dbc2ec8207040631040178c2080630634074804d06ca0e2c5ff8c5702f60d94026838b029604cc250818d17fe03a462b8477033630740ce8031185e081c61e85d3031500c60a581d902660d9402c85dd0bb200c4677419d809a0e2c1b28133029606345ff80e918ae066c1188c1c833712840ec8203185e01642ef817b8cb617b462c850718b500c6018817a826b31c426581d9017613b461a86590406193c09a8d80831b005c09980e9009a052c0ec801d031a141c0cd838b18e631c425384cb017630d41018c21026a09dc2e785d30cae19442768d8f048a2fac696817d17f102ee25380ba83370d94099804d0296076462a8c5918ae1284265819b0cfa02ec617419b83b200740cd8d4717f208f40be8d0883370d9462b8c1d09962f940ce85cf0cae13aa0c6c0e918bd062e675817b826e301a074c50b0a1a028e63a8365009a0e2c62d404d86ca3144099814b009a30cc1058c630406307c01a81d9001e007405185a10c522fa411580ac814704cc1b28c51029601346198207187e080c60f85d50b6e174c3288487006a31ac283850d025a04dc6338c65182630241188d81051a03641b680e8809b04cc0268141187d01360bd814b02660b4c60f81b906ca31440ec8215014601341378c6b04ee140c09685cf18ce304c2cc84a903790136096813718263024159804d051a17cc17440a386ca3144243803518d6140c2848c6718ca092411880a3005d05ee0a581330422318c251820d187e0764234846f025a04dc6098c090cde0f6c2ac854b18d1052e0078017010604ca09acc21046231c2099c3650266289428784d8826704d42878132826b0d9426c413386ca1eca063c441067e346205dc0610492198203ec6010c3e113a014c0290eae00a4219807d0c0a02ea03ec0290cf2165c24286aa80f3031c309407185de2f6a014c13500521d4c3528d5f090900a60078159003a02ac3a8843308d211841b280291abe01e4351869b0e16114c31a867300fa066c302814309aa052c00c8aa709921bbc0388ba080f304cc68e40299a3a10cc1b285bf0ce601f403c84070812050c0148605029500a6339819b0b7e0dcc3a88017001e0d9400c8c53177a0e3c62e850518c208cc06a868d0052146c6e48c3082971a4c242872c828f062c0c6830c826b04d409fc4531c4a18d209acc2b017504ce2df867306e60e6c0cd412b8136170a05dc6ab01de1cc203ec5bf0ce61bfc2b7407986ca0da42df86730ade325c06f851f07ad01de3a7874d0d9230ac395407389021712033c0cf00e5017e028802708c9014e1d68aaf1bf1012629983f280670f4470283d2805f08c40f68cee800319c4000402980a6052a000c02900022d2400084cc805300a4000845716a100a601984e908ee000403c8b27005e299402f8d950c8a190c3248cc505a2012451985d1076a01e41c18abd00522d5424183ec809300cc23b8079009209d403180670d39017e00081fb03ca07f45868af5146636ac67183a4806700045a6850d16b900a62b48567093214da000c04900f200040148033124204fc03e855b05c22c2a019c029000204fc2ad8b22805304d403e8b7d16c22ccc09f8569006611742a583db07c62b0c0148143147500a602f807900520e1405d4033826a01f45be813f16c22ccc0008079009215ac2b4818f006601dc25d8473070a1bb203bcb1500f22bf403b813d147501de030802903ce35742cc83d9025500ce58a8b330a3e01242b58569080e0c6c20a818f05560f5c55481b505220edc007803b120a11cc51d84bb03ce2bf2000c13f026a01f403c80490ad20c542b3831b00022ccc5b08b1516f22df424c8c27155214dc01983b500ee2dc423f83750c0e33cc0a3817b15fa079c2688a3b07b604ca0bdc567093215a40d04147800201f409f8b790ace12642b4813516fa14dc03b8b71137601246138b3300f20ed4554803308fe0dd430585eb0c0e33cc18d8b7f0aa6141c1a88b75005e35d45358a8b163208ac13982450492074c57e40778a1a2dfa000c00108f611dc03b4001828e19143218cc519e6))))) (q (q (q (ReplayFast.packedGroup 6 0x353c129822900220752114c03f091204dc33a403f868a009c26a8021193a32bc01f800e8023004400380aa831306240b9422384fa0bbc155421d8862026c12f4211873a0ff41dd40eb887203ac0b4420d86da10a41e0420b887e0812047c44103e1019e6cf83bc80b7087c05280c5011d013e02d84cf0a52139a011c04f0046019a102c421089d05762b7815d06e507d618d856700020a9c29f41ed80861f941c084970b01003e00783ce83d3003c11141e5801e2eb20edc00f14f506ee00787aa836b003c504419f801e28f2087c00f021d061e007868282db003c2794167801e059a0adc00f14b102f600780bc827b003c5114087801e021a016c00f0059016e007805a8243003c70640db801e197a058c00f024101ee0078e4a80bf003c7244055801e343a01ac00f19c9007e007801e804f06d40138035097e000418d805f01b6086c058807b033e0aa402a890a816306d401384bf0002017c10d80db1241015609d805480bf050c01ac035004e06d42b4840f082a19b436f4035804e02c401a8a37071e2d1201ac027036a00042b3805f06361b7c1618035079a0a9c699403580022b6457c8b2f094600d42868b64816306d4013812d062a0c6c16488150dbd01ce2b484070ace105429c853b092e0f42013c15b004d01560008055159e2b941488a9480ab2ab414782931539009e0da871b00022b7458a81ed0636086c01382a916f20a3c481807b00022b740b688e1046208bc0dd402780022b7451d821b162a07b45a481e500aa1bac05881db1666061c554802716fa04a423a4027801e000456e80270ad615a425d8473092201cc5b840b180022b7458a81ed063e0c5457e80b116fa12bc25b813d16e9079603d819f16c1076e00085690ace0c6c1e68497054e14e20ddca6b1b5a2dc20dac8df00bd067e2b48567092e226a0b6c001063e08ec6d6820e806b11fc01a82311cd1056e287805e827b09540b6405f96da051402f8b23027a1d9c5c985571722056c5b6413d964600042b4856706362dfc2ad87a516da2e442a68a8f08ba076a02fcb5d001e06d40c8813d16460004575856b063e15a418d805f16fe12d4239848b091a122468f8b91104a2e2c11e828f0462250202fc1b516460004575813d149e07cc0138569081e0c5418d8415071e11f40f28ac9059a017c2cf85d90cda06ec0cf41e5836a0b1c3d241b585622c8c0008aeb027a293c0f98027062a0c6c58382cb05922d746b385dd0bb213bc5c88b6d03760f8c0cf864108fa2dfa09ecb2316da06d40f481e500022bac0f684070ace0c6c20a815b17220aa40fa8d63041604f448483d719f907d62b4831506360b2c16484b31245056e00085690ace0c6c0ad41e980022bac2b4856705160a3c16d8b9083cb06d45b680010ad2159c18d81e502b7122c0ad82da83cb1d9c5c98b230aae2e420dacb2316da06ec0da41db9a6a0f2c15341bb80022bac2b3828b051e0a345c88ba9156106d65bf8b6d16ba12840008aeb08fa2c8c0f681b519f62d0401a838b1b9e067a0dacb7f1646156c5c840b1862a0c6c2a182cb19e101a619384270b62058a02cc00f0692087c13e8c9f14ae055c18e8b5f003e01a45c2402f801e00b403a402981e6382200ec2ef1ba9003e007801d0dce0cf43b68211005205d4648863308a500a63a8802f028a04c400e86e70eda003c058846906ce11bc05a83a7088a1d942a584530c66324435f873d0d72016471482710df500760da8029003a1dca0dac17d0da9007600e81530ace10d4474401d82fa1db410684530c6a16fc36a800f064e00740b1417f864e194a007c00f0e9102ee311861c8147150c326401d82b205fa007c0bb001e00740c184e30b0606e40da82f902f2370c1ad404d8a420dea007c76d001e060c0268427078a1af413686c0809b060c0c0876d009a1a1422086810d1a08cc3514061966218d2026c18103061db438986e70daa110471e401783fe07d45d2400f8306003c0308017068e01343b64017802e11a400780610686333c1a382fd0b0611a4236846f08c20b5c0588b470afe06ec285802f0286086203bc42519921812030c017142e01d400782fd030201dc1ad404d83b6110402680610d8e098c3604077803a11b411480a30eda0c8413c858303b6053c22080610d8e1b04368821d066610941a08565061a33e2030c427005238ec102400f801e143c5eb400f85fa170417e8461001e160c03081b700ee086a0e9c523087501de230846f0a72060c03b40618b06060c0e98143005e01820e9c0190ed9028e0e9802f0ace1d3c38281e908da118427381e50e96135c05141e983a600bc00087050a1e142c57582311715074e236856708c2139c0f281e904ea09dc0a180010ace036c10d81d284ef02c4236856708c2139c13a83590a2109d618a850f0b5107a6051850f1715028e1b28b37169a02c45b8838b01450796007801d0159074e37786f309ae1ba20bfc75f0daa026c35c40b181621db20adc7cd054d02c6058874909f61c9c13486b8816302c4283850103a605ec234846f02b61b9c2a6817e82b70d1c0ad417f82f61cf41b480c70176040c084857f0eca10041f740bb830602ea058c5070a02074c0f283510e6e02c43b980290c0a34dc0bf41e58e92141c280873706460b8c05880bb049639bc0be86e681631d7c230800f003a) (q (ReplayFast.packedGroup 6 0xa3e19e88d8825704ac147428d82560a320aec12b02b90016095800486c704ac2c5436180d20344674435f84de326a1aec60510bd0d4e2158634868f18144be4275816209d218fc43903390c660d1851a861737746608204861301ec12c43078b7e18d410242d18c6608c20f6c58305f21702016c2f9005905ee2c1817a82571d740f682d10e8e04ac35b42d78c7e16240bf42d185a207b43b5842706160c2418382d6861707b43b5842706160b5a184c1ed0ed6109c220844f0c6a16fc0b18e7501a21ada182c3791a7a125c2bd42eb8a3e0fca174c27b05b2270a170c09101be02a2166c081022201fc00a40eb815203ac07880148587110411840ff875a10dc29989f701fe1c246d683d683db07b43b5420786461494161835283db07b4211875c83db1b4c0c18747040e1b4c16681ed05a60b74173873b0df209f40be811f0dca1adc2d18ce9016e1c92166c6d305c207b60f6844105990b861718734840f081c3b142db867201f216bc36306c2053c2208db6859b05f437242078da61dac3ae843f059a108c10380f5008e0d741b18361027611345968b290b21081e211835d06c2081c05442cd8ee2060c166843f05ae159416d836306c205f422686db0c66053c2fc42db887e0d8c1af823103da18cc31a86270ce60f7c2ab8a1a859b060c3b886a90eaa1d042b2817d0dba03bc22182cd05c61cba16bc425085e1d520f6c36306c2113c0f68633060e0c142fc4191884a064430241ed86c60d8403e8309061636da023c43903da02a402383cd0702124c04642078122081c1ce40bb873a02ec1dd42d183021b92161c5fb05850b360a7836306c210bc1ff82ca82570d741b08769086204aa165c3291cdd0b1e2a2833f02120f82161c3bf07ee0f02160c1a7098e086a15ec51f06f50ae607787f6846f1c2407f86cf046e0a9a15ac0ef101d0ace4fb85331289079e6248bcd03ce30e213ac21f050608f465680410029097612e8c5d071a31b212ec391071e314a115c27510310796661822883bf068c56b41bb8882235a007c30f04b90036006800e82ef00340bb41b5801a07920cfc00d0375061e00681b482db00340cf410f801a043a0b3c00d030d056e006816c824300340b340db801a056a058c00d024101ee00680da80bf00340584035801a01ea013c00d00bd007e0068034802b007c006c015001a009c1358744801b1bdc0ef800c802b00540efc22b004d07760ee8c2d1836077c5dc42a5884a332429342a1834e198a14dc5e9008a0f52149c1c10192095a148ca070472223a147c0d900ae161a146c057010a163a13bc2a11bb109d6413852710410906171807c83eb15a40fa403f87e200fa04ac33f0129085e0a98664810f0c4404341e986920af20cac4451875064e07b865c82f334f4120417782da07a209ec30f0bad021e18f813c80eb108c49340278e22021c388817702f21c443a28027066e135427181930e421c64194842f0ae619ec2c4835305a60b8c03a8714832709a435786a1065210bc2b9867b0b120d4c16982e300ea1a420c7c5670641009e26a802103260654013832082f305e43a28711010f060c04341798e22021c13a818f02f20ca41918a670de21ccc17d807482f3063c0bb84d514ce0a340bc834904ee0b4c03a821684ef39bc2ff875b0ede19cc13b428d82fa1b8a13bc42f198d09d613886b484e702dc674422f803203ba114c32d0471085e17182dd0e5100c6176803080eb06540c7807484131624329418d884a0ca4171818d0c0907162128a1b032333041d0418b95f60d4a04ac1091415006e2a281091829003604a82fb038a02540c58463001a11c400d81390a7210e40568168831708a400a8699038a147c04a82d30322063c33f82f502821a5c10b84bf031605fa0e2c1c5045e08a404a82d3041205f4345867f0d2e0ce414c86a0845f0714114809505a606440c782f505f6050410b8273045e09d42f284390a12160213ac015030901f603e8352845f08bc1a985ff0d221a9c35786731c4109ce19e83390db108c6212844e845f0c8c1928700845300543a2826f0e21082617a8095832a30146a2812d038a02542d1868e812b04b40a184bf0322082434b868b06720b741928c2918220ae404a4209828609bc38182dd0a1e311a0e2c0150e8905e60c881930e0d02a621c8168812b0d4c3358560802b00541a287110e46098c35a4015804e005203ac2a701f22ce200ac193032a0c840068015003605440548074810f00340c9818f0036071202cc081034a084a01fc533192900c60df8cd4805b09141a8822b00620c74013834514ae087c18c8b5f010e0d6c01f82ab054e068c281802d11fa063c02c8d3102f20ddc04a89170a8a24b204ac411082e02520bcc377004229245bd8b57163e0e3c250863d0c8e09ca018c027068a087c6578c9d006208240bc8031068a009c10f8a5706b613fc043873f0031082611e81af0082003a0bcc03101220d1410f88e7004e32bc52b835b0b06138406d80ef0cd2021c0538b5b019a203c3c3851f09aa0822018c027193e0d1464e821f194a08ec0d6803103b6031459a4031843e08ec1a28027195a12544738caf01b619a40358030807f087c0138345007e28b418e8320807f0d1410f803f047a009c14d832102ae05940bc403f804e13540108c9f068a059410f803f08ba) (ReplayFast.packedGroup 6 0xde66f9840307dd0b1622981210c7e16243c5817f0fd9077e08c84470a1e141c00c8585026e05041e0828f03be29a420583e682f30de424b8178824b017c0928184833f0ce4460412595a60ef4103824b024a048622c819f024104961938269024a357c11c41258ca6260a090c27d0696049470e812105de0b121dec05f077a06121e7c81b011e21321dec05f14ee0ef21e6c829011e21721b0c42706c10f2e212842710e50eee4e38a0d085a223a103c05f040e0612161c1190329081e10383f1040e111408c8df8840f017c0c28ad30586017c10387f30fae1e041bfcd5f0859081e40588050f161f843ea87fd05c60db4071833b040d0b0e02f82c308a618d42df89eb136208a443a42c395a6017c229863f0b1218d42df837f058610b41dd885c878304641f543bf919e22e461588d0877b09a442e43b7876e202a1ddc33b07650ede3c587e11856204a1d5c8cd018e27421d2c9e104d2264a1bfc9f104d2267207fc13b015103f619e83b281e300541c280f102d10376287846a80df34e44d785211355017e06e87fb06fe01bc07e880506d203fc3f082e30646108c02f80d70f460cf403e405f81fe1f84171851f075a10e42b38151088e10741cc805f0a3a0fbc3ea85430676157c33583b280df0374405880508461fec1bf817d01ae1e8c102833d1cea346c31f80b5020616241d987e1147201bc1d1c7b504ca1f521bfc39106fd0e6e1cd862c86ff03740be80d71316113c31a86730ff6204c1bf880a8737381453143018f3a1e5c1bf87a085ef1094210880883ff07fc0f3425d948233741d883ee84b70ec4658424784ba091a0d2c21f15a1059601c80a8814f029c0d2824281bb03740b2842508460d0c07f8a0682cb03740798165075a0fc421b84dd0e11059606e825b02fa0bdc22084510c66324404789910c6a19cc4f8839b13f63774180817502e602d40818164873703cc0a885670152327c05280a7139e044c19f8175016a01ba12dc25b01ba0e6c134827112010e6e07982fb034600a4539827d1472340c6a1857515fd096e06e817d05ee110422780dd02fa0bdc19e84410c66324422a8175020602d4037816582ca13ec0e6c40b093d059602d823502ca087c079814509f6219c12b8015039a13ec6d2813d19b901be02d8445046a03cc0a8856706d202a42958531193e029c03d801504b6104c6d283e715be050c03742f791960bdc465823502ca0e2e138889e82cb087c652816510ce0e2a0b2c2fb034601fc71640dd81ba107c0b2834281bb0e4406e42c384d22602139c6790c3e0b0a06ec17d0736110413989b113e208143198635192219cc0478527132203744fd427382fa0e6c19e844107460e341398980874705f41cd8441067a0e344de82050c6a19cc1bf80dd138d0e6e22988cb117a0c8c46b86350c7e19cc2c4837f0766194c46e833b11820e6c45b4165875a0fc40b24391875a0fc421b816581ea03f40b480a50226127a06ec05b14ce0e3c0208165022602a4053805b09f6138c5338391011a37641d885190526037208ec3231925044e08e8112870b02941c2439b82a2087c1a483650723138c533808d093214f21c7c4e319590d0e2108342871b0c8c12042838506063a1c5c0a500290e1e2128423140d0e0e0d18a6686d3138c046435f843e08ea1aac4210846233a1a1c42314010bde13488b68227044c00a42f19026149c3f042a785ee0c6403484e303720a9c1788cad0b82163453342f386860bca178c80d06d20a9e18c8069033a10d417b84e3042e20341788be1062208f40d1888b054e274c4d982e913f90a9e1538452868f060403442f78632160c03442a78c6a16fc11489c0851f2b2c6fe82ae842f060c03440b786aa0bdc6374069941e27d4034838d101901a640680b7101a085c034831909c62034533821f195a13ec0208d2104b2222c1478349068d01a61ae835f04d2265c45a809b00d102de501842302fa074446c845119d202dc31f80b51342162410f84fb04b20d244ec8653064609c44e082a71259085e5698382817f09f417782170746045c1a580bf07d10e16053801486eb036c12c435f90ae09cc4114005821a16f4002435d884e108c43e4319863228421a3ca0313b20b7410e4319901a0d1c18c835d12e6060c44480ef16de26fa1aec80d068e0c640c1818103a225d471f888a8633283c1af8347063200b40c081d106b90c661af8347101a0c641b4c92d04ce268218cc18111b22684445808f06d20c642e5435f83060d1e1c28185101a0d1c1c689f4868f283c40689f5068e0e14138892d03a20a3c21284fb0b0a23641538451084a18cc31a8c910ce605d450d8cc7016a0dd426a825701fa198c3068510854f087c07984e105f6068c4338ca5001a0a9a1a3c80d06be0e1c1c2880d071609a4138899f116a23ec212844108a218d431f86730b12286c165851f05a629cc1a3438b870a20344f9898d118e023c648863313e60b0c4634385901a05f41c28ad307160e36137897487172574437807913c90e1e49d826912b90e164fa838384d226821c0c32d02c50dde0478c910c661104211845086eb148c29089b8859b131c1668e4e86bb10941ae835308a10d7621288231a6e0d721b7c42508a233043124369884a23644e085c9011d07fe0ff865486cf0ccc18543658ad2335a06ec0dd0029))) (q (ReplayFast.packedGroup 6 0x74e3de86130f01073e31287ea839b1f9c137894e80c3018422941c189f21a520dec3491a21014e0008052836f0c944bc4081810221d2032c42300c906be04e86fc835b29c442e419f843619c412341959162184c414418b82a232ea014c2fb0051062618b8236830f0cf40cf417980120a9a0b6c21f083500c61a4803082cb0c9c0c5415b867a0622027c491009d04a62718580824b0cec19e88b6823300243df40d5884a0ca403e40d1884e0c9c03e4083804e15f2040c61312c501ae213842310a5007e0c3801f09fe0232032c36f0c4a135c1fd839e80c718c44c8405f82da02a2022c1b7008a01040544039806e0592010c4d3004d002602f8009068a00e41ad802d05e605140978345043e00840404053843e01aa01cc05f001213ec3348183023100860108aef06390026004805f00c6060c1e283f103020eb401c82f301a20be407c81bd035e06b424f837d020604b426c83aa8073111402f806307e2014c06882f90032019401c808281a3002402f818101ae018c0d0818301a1014e031819500c60fc41d68053088a35ac24f405380be0bf403183f100a6143c06e40d190261f840e9878a819b29c431a406380be049403182f906b6060c18880d109c606e438f80cd0a56056c06a40d180be060c004818101a1018e004805f024a018c179831f10161f843c582e90fd9018e004805f0302035c031880b089e18d433982f0824b017c00485830302060c068c0d70f16204c4058093866a0c2a01cc03b00722b2c39f406383060f1202cc33508820c2a019c1fd03de3092009c4ad043e08040e0835f0cc60e1414380b08013002402f8af3002617041a2821f005a0bcc0a2812f0101002602f81810066060c0098059131e002403184e3037208fc121831104ee0d6a031c05900be06040098033088a018c0c1898f05e6073c04980d105f20d6c0f383110bcd034602f81830066060402c806300260bcc0e781eb06220d6c0a281788127060404982f901560d6c098813b07e2097202cc129088a017c0c0801301aa016406840d5968e0672068c0d10122060c06a82f906b60c3c50c8d4c81ab22040ff403380be060c0c0801317c20cdc188844506a200cc05a898f194a08fc06a812d0286138c4408e751bf2081c46b40d580be060c0c0801317c20c44019898f024a08fc65282fd05e6035410c837904a2333c23384e30a72092206ac05f030606040098be1062200cc4c785e681572f1c06a8bf0806704a40198059825a050c0e6403380be060c00982f30252034400880330c1e0162019c4451a520e9c01981310819016602f82fd0306004c06882c1088a06045f08337062a0bcc579821900b212fc26280ab02ee0e641d8841d083e077c0dc81a10a3e114c31986350c6e32442df85950aba158c0f181971a360adc1e78985085a25ea0f1c0d1012220a41c088bc83bf024402f8183030207fa0ebc017179904a6282805f00260bcc2228129025a050c1f5825b07cd04a609481cf00be06040eb846b00ea077a0ebc145025e0fac12d849e82531114009805f05fa13dc57f81a702b60ec4094812d02860f9a094c4f70306037466780110a0204a209fc20f052e0d6a094c23f06222f82090c57f0af610d472240dd85fa0862035c1c900d600bc190401380be004c0c180dd0233143406140dd80be13f4009407f839601fa035c285039609d2009c05f0b06046402f801300c60d64117850d03022cac049806b01b904661df811881270b7c15f80928233004c02f83590b0608bc283811901ba073c22c81d708a618cc31a8c910b7e19cc0c183f111020f641eb83bb027e267208cc2bf03020b7c049c4510c6a19cc0498e2111fe065c44e409391e6065c449406383022c3a019cd29199e12e46d240138512017c1ab80330026018c0c0812d028634246968093194a08ec10183c10103048424f407f8a920b3a009c03300be0d5c144822b075a060c0c083f1058208bc009811f093d004e009800907e20eb44c7837d0126127c0948ae907c20f52019c3df07a6017c144807f07e204b41d683570306020409b8119080200ca08cc0811aa6151c2a480b1074a080c693407f87be0f4c14483f100a7020403f812d026e078c08c837d00a50f860398c6e80cb01946fc4195823e06521efc3d30512143c283821907e2075a1ecc08f11ba388445e43d790b6181442543d384560efe09681430a0e0732115c05f030621ec0c08583045e114c3198635192219cc0ff822b032e26941e68cab130108ae115809b077d075e22283a7081610340eb83e683ff114c3198635192216fc0ff428f83460a3a1e0c2cf0a920e9608c82c9050a05da0ffc3cd06e6058c19689c683bf077c48041eb931e002470041e783ce07fc5dc81eb18590de6035806304310a261ac805e840f32fc45e8c2b11b9078e69483ea83bf065c44f41cf9c36380c0e78e23158d03460688b9f01aa2f4a068c0d301a22e620bccbc703c630da092c23f092a08ea090c41505120c8208cc4c7194d017e02f8185058604943fd805f150e017c0c281df00be081c0908445024a04640bc83c1037237cc1bc852b0806153425983a5093e050c12343c193e221d409f89fa83bf017c543820700be00640c281430242077a01fc435007d0ef60d182ed15110b160a1801884bb0c3c12e412580be061409282c5040d) (q (ReplayFast.packedGroup 6 0xfc4040830f0502008c2ba84c900f62b9a011c54f0b0a091c490803300460a7406240cb8276032c2ba84c908ce340c27c84b5148204d418782548197161409d84fb0a22117c0d8813d148102f61a4827d003a046c32581cb044636245808515000200be01780bc81030f1c0b3404b85061fe2001c17d146a000a011cbb903fa3122001c0230a3a02bc1ca810f072e2acc096804b092e0bec0d48acb0a3e04c453b80cb03b2048c0c0834d02d60914001852d0611008e05781810a3a29dc5598a15072a04c4096810f00460abc14d80808047060453b8069087e28540918585004612940a94023830229dc040824d0196102c5a38918800701a421f858502fe300c5e380cf0006008a0bfc885089e18d42df81db0329054e15f817f08a1048e2b3812304fa045c177811b055a192c11281cb01da054a091c25305f62acc55d8123062e054a040c069087e21ec040844e84a729dc0c0806908a602060bf86350b7e094c138808113d5094e21f828f100905fe31f85890c6a16fc3da825302fd095e210820b075236820e9c1d30fe105fe47288e302fe20aa129ce4104de20ca0f7c09b03dd089e3f5895304da24520fdc963009a27c2051c103014507e641487a31c6e22c20afc4271c76057a0b7c4bb07d503160fd81f91792155c5e5405f818a032402f41678bd20f2415740878b9a18d2001c5ab000500ce019816e80ab0704043825304b213d402a853502cd079e0f38bc683d707ac59a41db8c6a076c15041b58a1a141c0da822704b1021e18b8257010d0536198842702990aae1768bd4849b14d4296807a83b718d42df84271c6e0dcc4bc405f80be076c57b4153869a054c126802705550a9e0e58d68854319cc447837b10910656143811986e60d3c3e240d182f2034408c816300c6060c406835d03a2065c4568e3f1045034608c819501a10a264bc828910910656031819502c50a6614380790c260c1c4044195801206540c182978882108c0cb828f88461f1c119878a832b060c00484530c6a16fc0ca40d182c6034408c8009030607c64418805088207c42e585bf1c8225ba144c09312e10a1e3c4878506ce1de20ddca511c7e14840dd42798f3a035c1854119823201a2118c8dd116201e441441198462058c08c81790846065c6c3411984f2058c1348261023109ee401830b0ffd09e613d823104f2058a0d6c335035909e601f89e904f109ee0b1827b04610a0e3de83670fe509ee4f18279832e1fea118c0630461034603188d2819b034416980cc847310942138826846300243c8422d884e10844104203884a108446a41ad8882346c73a844f035a18d2056c043015a022c0c541ad8b7e080a002c33d084e11041028ce901a2346c31a805705ba16fc002416381662602066c0cd046102ce059827b05f210940b18179074218d40c181ac82c7018c059827b116e060c0b1883b066a1edc2208425089e18d42df82391271058e45b82f905060ccc220814f084a15942278e3f0c6a16fc33985af02c615cc13c827d045a1f2419f830c8507060c45b8441084a1dec22781830c6632441e6427b80c622dc4c880b30652110419e82d1192211540ba830b084a053c2b2844f01aa18d416982dd0b7e19cc0a382031436147c42e80f31c0e2622101c05704060532059c06304f622dc4d281830336160c1448441089e18cc64880b305e605e435f898884f7018c14388b7134a09ec21183f700d20b1c4ca8049130509ee4c8833d0882113c31f858905060a3c05984e31312088413d40b3888202ca141c33d1a3603cc034810913121f5417782711b120a0c0d18900850f0a1c4c8427b90ba09ec480428f82fe2172144c42708422152143c009050716d43ea400586620d3c04b814d0056001213dc2e701a109de08480c681671f5449f8e3f10b9018e03180b303022642031c063016606044d8427590c238fc4a4425d82c203e417d828e84b718d4105425783563522031c0b303021fec03185ef02f2109c1d0863504ae099c48f425782b20bec0d18a7113f6138c6aa419380c61fea059c19301661f520c9c0b30b3605e40be806b017f0e8431a85bf10ba1da44cc40b384d21f8413480b304920d44004856702fa138c05f8069087e0f1419d8257064e099403e82d30326349c0d188b284af05f43c540bf877a02fa128c26f108902ce0be826910260ca41e2833b049205e421f826506160e8431a80d50ce60b4c16e8a1b14e202cc28f83f30f0909261a88d86836f223c4bc8e411025002e19481b6800f002c0038126811b1394297808c84870c4418b82f5059108ee21a85290251086621a8218846f241c13d8912800b038400241e985c607a2022c4391c260112110c2ef0712068c361862f044203b207bc36d187903b607680f7002908be13c82ba84570b7414c4021861e0c4415585770041086e15d830302b507a61738906827f0db45f340c385ce228205bc21f068a159c18f8583033a138c1c781b90b821024061813f18ee2d9c0f480b6843316044fb8b66841f13941504207843e0d24141420381b205720b2c52305c60592100c425198d07fe33982bc83df1f9c04c894e83d7089400a41238386048a0f3c1ef1845078e11281bc803f06fc20d82570382089c00f41df8a3e286a09ac317055502ce3398329143615cc03e851f09aa0b4c09a80b31061) (ReplayFast.packedGroup 6 0x12c00283db0fda007613e83490446007415382c880971bd415587388073006c0f684411c7e1fea01bc3490071006e001801b1162006c424801b12e2016401b401b8006012c414805f0662012c00d800304f1017e025800311b9012e220801b050e2214220844f0c6a19cc2df8331006e08542b9403b841218fa01bc8130037006c01b84411c7e22142278635111e0a842908886807306fc0384037806e006a012c441089e18d40a78565066a0c2c0a381ac8037000c4148003004a2214455801b0cf2165c0fc40258376237200dc8171bae22ba006c27d0062028c2d14007800e00342b3801b004a03cc054814116320c3c18b8ae30072017a012c00d000607b40c2401b84fa0bbc0364017884a109c423400d802e001c001800d003603cc0c187f90f2e1ef401184250882113c0a181410c6a07fc518401b801a005c003800305160f1400d83b501f20094220844f0c6a16fc01d82f9125e09f402586ad0f8a1e243f58119029a0cfc04b809f1a3639d4082812b15a9012e14580f905f224bc13e83c50882113c31a8673076a032c1e287790f761a2419f81ac80770f14220844f0c6a16fc0e940258f421dd43c780790f35006e00683c5002e001c001824500460be400d8441050e113c31a85bf0232009435687c51012053404f80e101be24bc13e87eb067e346c1468e74804b11041438673066a009414c827a804b375c3e04023809611043cb400d800e008c07c800d0046005c0038003004a00ec220808b00ea25e2045c44101f20be4212844f0c6a19cc04580cb86f6147c0a18a3081171104212844f0c6a03e417c892f04fa0c5c1a2808b067e39d405a8ae2811716fc41f81ef06e500ee001803b113a09b4457403b800608e401180f9002e009417c803b011610fc18c83f11462147c52888288117113c028c6350b7e07e201dc003116100961e58a9b08820144012836f1c7e21aa012c441089e18d42df8841090a2562011c017004a060c4fd80230882109422786350ce618cc6488007004a022c00b896306f6147c06582350282022c079892f1c6204d4187803b01b62b8a065c217018f1afc4e7408b81e609f4177892e80eb38fc4474025804611040128885089e18d42df81b680db0314497405190e638fc4b0402580461104442844f0c6a19cc00b8007004a014417c89e7110a0cfc73a80b505620d1418b8ae280a30be42208885089e18d433980371c7e0dec28f805104fa04cc1548001018901462908864806f11041444025804a38fc1bd852110d900964ad8dd71081008e00b80030036009401181831c6900960c188c88047000c0c188c506ce229a00dc00700360c640018a9b05f20d140a1812d026e24bc18b827d050223f4045825519620faa00dc003040610fc22786350b7e000c10181f8801b1c240a1814115ee28c429a80370019005e00d802301e6001c00b8075028605041a882e70b0a311a00bc01719d20b4c05a892f061e0c5c13e8ae280470d44001818480370d4400d4019835e342c45440178882113c31f858900da0b2c2bc4007800e0be417781450046005c012803f00a2273c19f89f10ff6108473a8019018d0146001800705de009416981870786110403a807d064a23c2012c00705f2006e0018a9a802f001c17c8003004604bc0a282ef05a601a42a780511536005c012801b139d014600c816080670cfc08482c707ee346a012c025067a10fc0848d1b02b6108419282710f810096138826b0f75005e00b890d012a246a00bc43f00ea0cf468d807d0212005a011c00705f2000c0c280250b0a008c097814505de305c019862d0bd2079a019c54f063231f41ee8c6a804b000c00382d305160be4177802300660f6c2c2818502b204e40978145178e302c60b805101b2009407285b30b72042c6be89ff067e16140368e750ff6031e0698bc680670c644ff803280db110419e8cd100f90136084815a806710fc54d844f0c6618d464886730d7e00cc4e489cd009a2532019c33d01aa089a011c00705f2000c0c28139025e051417782d300660b7c3da82bf02b20a2c5e38c0b182e113c02880d9004a18cc31f80e5192216242d980230b72042c6be833f01a639d2019c00705f21612011c023121a1afc44b4023953639bc35f8017864a238a003c03300061d0c0c280f3000600cc3a18185000e02a457b828100321794719829d006a005c0ee40078066000c00380f30e860612003c0330006008c0a4810300da001c01f80190b820614023844909b2243c0638898800f001c036c56704fa046c040817b163203ac0c24033806601b2045c16f03a9005e25a801703ae2ee200bc01703ee306a00bc1f3002e3092036c02300060614079814900da37b406587090d9e10dc316831b0086044c0458d788197000c011818500da161427d80cb062e04f418784fb04aa12d40d88510819711140798dff19ba290428b83e480db008c001818501e605240658007800e06cc187827f00d9032e019827d0692000c6f6818501e637fc57b86cf160207d429b816919ba06f4642824f19b22d1a062c27d02360204076406d800e049c0d98d0100da3612040c15703c5008e011803380321702011c003030a008c07f8af705020c5c1878b13008e006471984df006a0c4c03d8255096a00cc12389208047000c0c28131027602f406586cf0312)))) (q (q (ReplayFast.packedGroup 6 0x108c1d04043800a1e8a01fc63f0b120cf41d987e0807703a4105400d800a003201cc005030900de1a0899080630014458402f867a1104120402b8006252a010c33d0c7e16241d9401b867a11041c6400b905200160c0800500160b0c034400b82fa002a00bc43f00ee27ea005c017001610fc00cc42700061f1c4b7894b03ca114200bc849001710fc00b818100161e2a00bce3f084e114431a85bf00b9002e1378874800b05f4002400781d2211a002c0050302001c00c89f0800f29dc0038005002e002c0c0895b1c8e38fa00cc97104c2267200bc005001609bc4b8400b800a202a003c005000e06044364007800a09443c24005800a001c00581810325002e53b8003001616fc31a820b068d001e00385b50491001e0028351000e000c10586350b7e002e21687e10b26252a002c005001606044278780801700141a8884f154500160c08005000f29dc03440058302000c105863f0b1228d4424886310ea0474137877e80070014145800300c6002c0038423084e0014145800300c6207a003c28b000a000c03180070017060c3c840078516000c031800500320342002c00b000e0a2c00180b3000a109400b826104c61fe200bc7c504d22582002c00b000e0a2c00180b306820014068843f032e113c68d8635021219cc00b82610ff21f8c175837a802f1eec3de87c503be0fca005c28b0306001c00180b30016005c13183c4800f0014003828b00060344059801b04c200cc02482630fc5006e00280070516012400180d107b602cc0158033009209a43dd40078336001600280070516000c0318790800b0a2c0018063000e001465e400780360a2c00180b3000e1084010826104c61fca010c0070842006c145800301661f04134895a800f0a2c00180b30036065c6c1828b0006001c059401b830621ec005c28b000602cc0028183032e1e2a002c42702b20a2c00180d100c6001414580030166056414b81f0800f065c3e3400580a2116a001c00500160084001800c800b002c1a8803100d210fc017801b000e008400280f9000622bc40b8425065200743e582db114900c60188005075a0fc42a040318006039c005402f80160d440018cda8017008465f800b00360c6421381590042000c00cc0510741002e0178003000a0084018803f0032060c4648e35001500664138775103e00640324031902e060c453402f82b2001401f8021000608c4469402b929a00cc4ae402188a600bc19e80210056085c00280f9000e007417d801b088218cc31a8c910ce61afc0ba80b50a9e0ebc02a830f1bfe147c50d895304de1faa017c0210056085c00280f9000e00740c1801b005e00c41fb8425058e2732018c3a1042d00be010802b042e001407c8007003a060c3198c91018d00ae00280210e1203e4003801d07e20eb43168a63008634ac0e08d991a75008600d8881004211042284021804218d433985bf003606dc31288051c82220a010c01b002e1104227800705f6006c22086331922008418c802b04fa0d240df811102360b246658015020608945d1817080571afc4aa40218036001c1458005006e25e41da89550c6a16fc3198c9108820cfc0b981750e1e212402b810502b9007617d802f0002362200dc0050a6603e400382fb020216b45558135061e0a0413f81ab00f60dd2006c26f0f45002e1b788c2800b000c005801b001a0014079800705f600ac0108003000a002c006801b000e03cc17d802b0672310c00e8203089e09bc06b401d86a218d4339826f0601006e005800306aa00142b38007005e007410b843f0006002c006844f0c7e1624460801b116100be17d827d0222020408d80fb00290076003800d0016000c01b801d004322941378794803b22c4125801b864a194a006c00b000a000c0c188ca80170d0c005801b000a085c003800d003a0cf417d80f31a3609bc08180bd0fd9007619e81091a35003600280070306006c10b8441089e18cc64886270d7e0bec4e7800d13e1006e005801d00361084137880a8037001c005801d088200142278ce9016a006c31a867304de001c01b83250076073c0e6401b85f603cc00d401d803a001401881830882113c31a867303f627ea00ec005000e060c01789e30306273c19f82fb01e639d405a801b8382011c21c84fb004206d2005c01b003a1104005401b800a001c01c82170036012c19e8ce91a3602d408181090556255201cc039009710842118966807300bc4aa896f000a001c00e8ce9016a070402382c50071011e21c8e3309b6020a01cc005008e007400382fb12e2259416e80f68063060c6c8402b84fa3374018400b92e225e4005830a803b001400dc18312c5001600180051162001400d88490882109c227863f0b1218d42df8633192207b4015896308aa323c04482d70206037c169801d12a900ae2208427089e18d42df8633192207b41ed896319d211546478bab05ae015c06c802b010a04342dd870f06c500160028039000620a201cc003000a08b400d80390006012c01781d1089e18d42df861311a500be1778567018a088c295827d1602362408d8349023e01fc017404b830e230411588d2807307b44654005800a00e4137878a8073006c0f68874800b00e400283611015001601c8361067a0cc42138441089e33a403e8d1b0c6a09ac05a82d3020616fc33380df05ba) (q (ReplayFast.packedGroup 6 0x7c00587a31052237446984e3084e10fc134809b08a2232c31a81a10b0615ec46b851f07720db4466401f803e05640058269197d007e3d1800b804200140bc800b02c606444d2400b801600140bc8021011e32443198377140e10941d0400b800a05e4010800b02c606443e9400b80160084409800502f20d043c581910049002e00f80370306002c010803f06ee09a44f5403f90261fec02281c50066147c1f987ec8043002c010803f0086068400240438faa21741b08990807f0014010800b02f206840f083410046023c648863304d2116c43a40238f161fec01187e08043008400f40378012085a00fc005030605e400f816313322644211803586460122010c021011e32442fe8377001600140c181e1136e03f44f54021801600140c1817903c220143fd87e108460c8c01a400b8016008401f803710b900fe01f800b004222140cb403f801600841db87d50f16204c145834100490086005802100120c644ff819702c6269401d899c8043002c004831905ee202c3ea88130076082c1a087e10c6a346c079867302121fb40c1822303be1fea005c021007e011c0b1800b00862672023c87b032d00fe010803f0096058a01fc87b06820014271817910161e2c0218d1b0fc204243f682210f6a09943fd858305e5008621c8005063e04a428f84410686113c31f85890042065c023402188820d0c004844f0c7e162410b801f1a36041c73a8159101620143fd86b30faa095c01f802101720dc409585b301c9012e3e780430ef5011e0b1802103062642022c1910fc100fe10583a900cd00f62df825a80130024002403982f20012018c0310c6900962128024802b044c70f8014806f058c4ce8c2b134900d619d804880470cb42138048801b22f4011843f001900c617c8a708047232c46e88bd024a0332010c12507650076079801c803f0cf401b401982aa081a00bc16312fd003614580d0800f38ec2424005800e00340c180051162110400c400b91060ddc42e40078016110400f80071c7e1ff2003c00b003e000c00384411c7e109c3f08cc91955001e0058441003e38fc00380231025001e0058441003e38fc409800b0882007c71f8427001a001c00280030b0610d42be851f002e008422787af007e18da00fc01f084a002c220800d0306000c22786350ce61814431401f801a060c002801f0f0621e40578877084600c200fc00d0306007c4478023801a0bf400580070306000c2c184350e860d6c2be857f066e14a401a84c5170e013c0cf8143026e00f41e8840b016a39d41e2826300d5007e0068183003e011c3c4401f801a060c001801f004609b44174023803e001c21a800d0b0615f428f8183015e002c22980230c6618dc6488595011e00e4416401f801a160c001867703061df43bb801f0089011e1368836801700144668003000a00340c188bd008e08e400588dc808f00340038183000a160c21a80af1a2e15f42bf8bf1078e050c28582468017181433c800d0306001411c85970c3e002c227403f8b2a00e2005c3f503f1001e00589710016003401f804b030611040018047040a0dfc003404b801a060c006803f0842002c057805106fe012c011877880a3003400187b90046065c0b1401980322122025c4410842113c31a85bf085a1de40cb883a808f11044a480931079010e1968046807f00340c180050016000c451837f102d00e61728ca8801700340c1800b000a235c01c84411c7e221a01cc00b1015008e2c18743028a0504055401f828a1ddc33b8022801700340c18039003e1084030800b088200fc152888e807f000c1b382748073007c002800300720cc401f8441008e0c2c3ef403f86fe1e4a01cc0050eea1104143401f8842003400280030072007c05780610063160c40e8877006202743a1814517e1007e21087830f321f64198801e8073003421080050b0602bc025803900c200fc2108441089618d4030800310c6220c292809d008500fe685813f103d00e6002800300720cac01f80470f15012e2c18304808f108400fc0e3003d01160cc82e5183500fe3ba8d070f36038c023403980421df2018c19710a1008e0cc8c2280431e4c00b87da803f1104043844e802f11042118232801b00344b18039004603d40018021084600fc04e84530c6a186400b83f114c618b4039836b073a0e4c0c540178042108c01f804b032e02740328023001a00e400180690066007c00b89ae803f01144e78991006203d405482f5037e007c6a382128097001400688ca807f00343fd4023801a278c0028003004200fc011806f013a019422989ef0c6a0ee41b689de807f00840018005007200344f18e35089e18d401f89f1013a26c429283b906da2782021c36d077100fe31087d70fe61fbc292836d041a0b841dc403184da247a010c9eb001b00fc018844108460034010844e8057108c19e8048801b0034015403f801a25ba018c031001b003401f84230006010c13787e0808f108c1b680470c6a112c1fd83f90175011e30c8621042100fe01f8039000a000c028804b0882011c531862d1a660154137818d0fb5015619289b505c62ddc0ad4051807e00e42b3804701ea18b405680a8808f01441a180030086011a028c005009709bc3cd4049887e0902023c26f0fb5010e19e8441064a090201fc26f000601a4021803f100a) (ReplayFast.packedGroup 6 0x15413780568047017413780508037008c00d4039807200ec02740458042004a01dc03b00c20284022403b813a02640234039813602744244005800a00a2018c2e900b100a60c08030800b001c53b8004804f0084003401d80aa012402e82e900b5006603583a300c500565b7804c8027007c0c240038062000c03682dd0042019a001c0310032007c009800305a6061403a8014803300c413e802105ce00ec0138029003a0062013c02100620b9c01d827d05a601146f6818506960fa414f81c700ca098402981a31bf629b46c4851f004e037c52a803880eb0d240df811719662f54121828501823854166807a8007000c0f44073800608da038c00305a901be0018bf280db000c644406b80061c72033c0030fd1019600187d080c7000c3fb40618006200202fc003130d017600189ca80b7000c4f640598006266a02bc003128d015600189ac80a7000c3e1405180062542027c00312d50136001895e8097000c4834049800621c2023c00310fd011600187868087000c498403f800624a201ec003106900ee00187b08073000c407403780062162019c003140900be0018a128057000c4ed82d913890096001888c8047000c476401f801a00da00dc00312be25a43fb4019800624f46c3401584d20b8c00b401380061f7417187f6801b060c00180190b0a003410f8001042e016c01184fb19120e4448e853b189a0bfc0d28293002a0c3c0098254803300340008217043e016c1b484e314ce13ec5b380a709320a4c1cd853d0a320052007c269006100360038031000b000c08a4001830605f4001801901de000c00c800d005e000400287f70f3e003c19e827d003a0bbc36787b10186201a000c003001a0064002821f02fa000400d802e801f000c01587f6801b0064079828b000a15b42b3817d0152003c006801f04fa007421e401f800600642b6817d0042159c00687c3064a0092006c01900420a2c0028151193e003400f4019803200cc0be81830006269c45d8109088615144d68c89043500ce0018019030626b400180190fba00cc36b40198306006201bc031000e09bc01ac00312ed006600c8523000600c400c832f02fa297c17185f1085e2812019c023000900c600189f8803305f4001800700322a044fc4019800600140a8821f1426236c1b484e314ce0e3c0a58b67034e029400c89da805f000c15a402d8006271200dc01b01de00ae0018329004b1e7c3f4844305ba0132010c00301dd007e00180f30f3e203c3f4880704ba02a416e8545045e0aca00dc0030571003e00187f701de26b2006c00d000603bc3cf80950fd1003600189a7012a22ea005c00316a5001600280098006268a002c00504d2001e0018810800b000c0c189f88007002c002800315a60014001800b005a0022002c01b0016001405b800d000e003c4e3401b801a002c00280070fc226c41b08ad311790036003800d10c5003e005817906a6116a003c00b000e001401c800f065a116c31a85bf085600341488812801f00e40068191111d001e003800b000a109c01c845b0c6a16fc1c08091071d001e003800d0072114c319863f001e32442c48869023a1afc43a81811051003e0078005001a1e2c006800b04e220e41078c7f047601ea007c005001a068443a4009801a0612003c00d001221ec0078319087e113c31a85bf001a0eec01d8006801f003443d800b000a00e421f8037089e18fc2c4800f003e0474010838f14ce01041388d2102da006a010c00d10d200c44eb401b801a20e4018892a801f001405b800a8003054407982ef1b1200040de400d801e05f4469800f007210fc005800502fa087c006842308a218d433981831196006c46e820109aa008445e8389071500860c880388037003c005800502fa00e4211843f001a11440c188cb0c7e16240a8843914ce04a41c78499014a09c400c889f11820e0c08e88bc801f003400d8423000a00e4005838706860234007803313a9003e00780048037002c002821f007200840128023003609dc4ee89a9065209cc2b984d504e20e2448b401b80360082011c151004500960108039004a00cc0058151000a0e3c0528a67087204a424c801913520e0c1388916804b0cf401a4019843e0d241b2807b00310086002815100160084011c05b09f60062010c039030609dc4e74019843e0d241b28cb90396014c058823c801f016c21c821f02a20d2400c8365031e03c403d81c90192003a006c00d0046060c005800502fa087c01c81510fc2204c3fd802101e6071418d80011285008e0c18022801b00342b381510016001401c821f02fa008600587e10f4606f401987ec801b0034145800b0012001427d843909c604a411d808d043e00840bb8b670a9e13140e184bc8047002410b87fb02fa0c8c402802b0f4500360c1800c8043138c094821f18fe2d9a006c80b0ff605f42108323005e1e8a005c039004a0084006800b00d602fc4c8402180161f52003c56d00120c6421f842514020edc003888680170034005806305160014010826906760d440118178806f202c3c58031807a10b2010c00d004100960c0800a804300140bc843f0016018c0c088751b1a109c71d8380803f10fc43a89f11b1a038c0af400d82fa002e00588b70042007c0058829001600140bc84250ada06441d0800d006222f2010c00502f2))) (q (ReplayFast.packedGroup 3 0x4601e8267006d002e003802f00020084002800d09c601c400c838f14ce087c048801118ee010410c8b671a4207ac0948337083e007412f82710079001601a826d0085000e0c1801e8003000400182fb05fa004a001c007005e00040228183000600e405780210e86160c5f1800504c6014416c80568007001c0178001008a00842c1835b06221d0c0c181a1033a138c0dc823f08061004202812117be00446968ccf004200ac001400580be0b6400b4003800a00a40a1800300163112014c0d3177100165fe800b0006037428283a68007050c1514001800e06040028069000200a4012818100de000c10e80328077) (q (ReplayFast.packedGroup 2 0x2122006c0150091002e0c08ad3003500160138183000e00140168025006608a42e3867b0b0632ac017400583060bcc0128007004200b40008cab0cf2165c2428032800300bc003800100420014271800d0016160c0d080b70af6323428f831106b60b4c008801304ce012c0398295007d004e02f8031002d) (ReplayFast.packedGroup 1 0xe00140228001001206040074001804e000c0c0800b196e0004569802300760034137833902ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22871 : (runProg 6 (evenMask 217) (s22871,get4 s22871 0) p22871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h44 h60 h63 h64 h76 h80 h94 h99 h103 h104 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s22871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1017,Z1017⟩,⟨(R u109 Z2313 109),(R Z7152 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3618⟩,⟨⟨(R u76 Z181 76),(R Z5163 u102 102),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1287 93),Z6130,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2529 49),(R Z7841 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3980 u72 72)⟩,⟨⟨Z505,(R (R Z5339 u63 63) u127 127),Z505,Z505⟩,⟨(R u29 Z1468 29),Z6434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u120 (R u104 Z2869 104) 120),Z4318⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5520 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1763 u102 102),Z6674,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z3209 u94 94),(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z35,Z5066,Z35,Z35⟩,⟨(R u93 Z1076 93),Z5968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2330 45),(R Z7546 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3708⟩,⟨⟨Z267,Z5208,Z267,Z267⟩,⟨Z1348,(R Z6200 u99 99),Z1348,Z1348⟩,(R u49 Z2578 49),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z551,(R (R (R Z5381 u63 63) u100 100) u127 127),Z551,Z551⟩,⟨(R (R u93 Z1499 93) u94 94),Z6528,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,(R u60 Z2958 60),Z4414⟩,⟨⟨Z908,(R (R Z5576 u63 63) u127 127),Z908,Z908⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6766,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3353,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5091,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u94 94),Z6014,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z2386 45),(R Z7712 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3765⟩,⟨⟨Z340,(R (R Z5257 u63 63) u127 127),Z340,Z340⟩,⟨Z1395,Z6270,Z1395,Z1395⟩,(R u60 Z2648 60),Z4132⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5433 u100 100),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1567 29),(R Z6568 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2998 u124 124),(R Z4535 u112 112)⟩,⟨⟨Z968,(R (R Z5642 u63 63) u127 127),Z968,Z968⟩,⟨(R Z2162 u44 44),(R (R Z6855 u64 64) u99 99),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3454,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5125,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1203 24),Z6064,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u113 Z2509 113),(R Z7765 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3825⟩,⟨⟨Z466,Z5314,Z466,Z466⟩,⟨Z1424,Z6384,Z1424,Z1424⟩,(R u120 Z2773 120),Z4248⟩,⟨⟨(R Z694 u16 16),Z5462,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6632 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z4656 u112 112)⟩,⟨⟨(R u24 Z994 24),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z2212 u44 44),Z6990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3503,(R (R (R Z4837 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4887 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R Z5845 u112 112),Z1024,Z1024⟩,⟨(R u109 Z2317 109),(R (R Z7258 u44 44) u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3633⟩,⟨⟨(R u65 Z226 65),(R Z5178 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z6146,Z1304,Z1304⟩,⟨(R u113 Z2549 113),(R Z7848 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3989 u72 72)⟩,⟨⟨Z531,Z5350,Z531,Z531⟩,⟨(R u29 Z1475 29),Z6494,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u120 Z2877 120),(R Z4334 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),Z6684,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3318,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5072 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,Z5986,Z1091,Z1091⟩,⟨(R u45 Z2334 45),(R Z7581 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3719⟩,⟨⟨(R Z294 u72 72),(R Z5213 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1355 u94 94),Z6212,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u49 Z2588 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5398 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),(R Z6541 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2978,Z4422⟩,⟨⟨Z923,(R (R Z5597 u63 63) u127 127),Z923,Z923⟩,⟨(R u45 Z2084 45),(R Z6809 u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3375,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5101 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z6022,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7722 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3799⟩,⟨⟨(R u103 Z345 103),Z5266,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1407,(R Z6292 u64 64),Z1407,Z1407⟩,(R (R Z2678 u100 100) u124 124),(R Z4152 u100 100)⟩,⟨⟨(R u76 Z615 76),Z5441,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1590 93),(R Z6580 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z3045,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z979,Z5656,Z979,Z979⟩,⟨Z2177,Z6871,Z2177,Z2177⟩,Z3460,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5137 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1209 24),Z6078,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u113 Z2513 113),(R (R Z7780 u44 44) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3861⟩,⟨⟨(R Z483 u12 12),(R Z5318 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1434 u12 12),(R Z6398 u64 64),(R Z1434 u12 12),(R Z1434 u12 12)⟩,Z2787,Z4256⟩,⟨⟨(R Z722 u94 94),(R Z5475 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6644 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4706 u63 63) u112 112) u127 127)⟩,⟨⟨Z998,(R Z5723 u102 102),Z998,Z998⟩,⟨Z2238,(R (R Z7002 u44 44) u99 99),Z2238,Z2238⟩,Z3546,(R (R Z4844 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4897 u63 63) u72 72) u112 112) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R (R Z5862 u63 63) u127 127),Z1031,Z1031⟩,⟨(R u109 Z2321 109),(R Z7346 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3644⟩,⟨⟨Z247,Z5193,Z247,Z247⟩,⟨Z1323,Z6156,Z1323,Z1323⟩,(R u113 Z2553 113),(R Z3998 u72 72)⟩,⟨⟨(R u76 Z541 76),Z5357,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),(R Z6508 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5541 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z6708 u64 64),Z1834,Z1834⟩,Z3323,(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5076,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1108 24),(R Z5994 u99 99),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2338 45),(R Z7596 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3756⟩,⟨⟨(R Z298 u102 102),(R (R Z5221 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1360,(R Z6232 u64 64),Z1360,Z1360⟩,(R u113 Z2602 113),(R Z4044 u72 72)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R (R Z5411 u63 63) u112 112) u127 127),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1508 29),Z6546,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2990,(R Z4452 u112 112)⟩,⟨⟨Z931,(R (R Z5607 u63 63) u127 127),Z931,Z931⟩,⟨(R u109 Z2121 109),Z6829,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3395,(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5105 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,Z6030,Z1193,Z1193⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7734 u44 44) u99 99),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3813⟩,⟨⟨(R u24 Z356 24),(R Z5283 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1411,Z6362,Z1411,Z1411⟩,(R u113 Z2720 113),Z4184⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5449 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z6588 u99 99),Z1606,Z1606⟩,(R Z3049 u124 124),(R (R (R Z4588 u63 63) u100 100) u127 127)⟩,⟨⟨Z984,(R (R (R Z5671 u63 63) u100 100) u127 127),Z984,Z984⟩,⟨Z2184,(R Z6894 u44 44),Z2184,Z2184⟩,Z3489,(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨Z160,(R Z5143 u112 112),Z160,Z160⟩,⟨(R u24 Z1218 24),Z6086,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u113 Z2519 113),(R Z7818 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3873⟩,⟨⟨(R u76 Z496 76),(R (R Z5326 u63 63) u127 127),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1444,Z6412,Z1444,Z1444⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),Z4306⟩,⟨⟨(R Z746 u16 16),(R (R Z5493 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1730,Z6656,Z1730,Z1730⟩,(R Z3181 u64 64),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5737 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u76 Z2272 76),(R (R Z7021 u44 44) u64 64),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3575,(R (R Z4850 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5060,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),Z5958,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2325 109),(R Z7500 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3661⟩,⟨⟨Z261,(R Z5198 u100 100),Z261,Z261⟩,⟨Z1337,Z6184,Z1337,Z1337⟩,(R u113 Z2557 113),(R Z4006 u72 72)⟩,⟨⟨(R u76 Z545 76),(R Z5363 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z6518,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2928 113),(R Z4386 u102 102)⟩,⟨⟨Z894,(R (R (R Z5558 u63 63) u102 102) u127 127),Z894,Z894⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6730 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3339,(R (R Z4774 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5087 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z6006,Z1140,Z1140⟩,⟨(R u109 Z2365 109),(R Z7622 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3761⟩,⟨⟨Z314,(R Z5238 u102 102),Z314,Z314⟩,⟨Z1380,Z6256,Z1380,Z1380⟩,(R u113 Z2614 113),(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5422 u102 102),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1554 29),Z6554,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2994 u124 124),(R (R Z4509 u63 63) u127 127)⟩,⟨⟨Z936,Z5632,Z936,Z936⟩,⟨(R Z2157 u44 44),(R Z6838 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3422,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5110 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z6050,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u49 Z2498 49),(R Z7750 u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3820⟩,⟨⟨(R u1 Z408 1),(R (R Z5302 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R Z6376 u44 44),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R Z2757 u56 56),Z4206⟩,⟨⟨Z671,(R Z5455 u102 102),Z671,Z671⟩,⟨(R u80 Z1651 80),(R Z6596 u99 99),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u60 Z3061 60),(R Z4616 u102 102)⟩,⟨⟨Z989,(R (R Z5697 u63 63) u127 127),Z989,Z989⟩,⟨Z2188,(R Z6958 u64 64),Z2188,Z2188⟩,Z3496,(R (R Z4828 u72 72) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5155 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1254,Z6114,Z1254,Z1254⟩,⟨(R u49 Z2524 49),(R (R Z7826 u44 44) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3878⟩,⟨⟨(R u76 Z501 76),(R Z5330 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),(R Z6424 u44 44),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u120 Z2820 120),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u80 Z758 80),(R (R Z5508 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6664,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3196,(R Z4753 u72 72)⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z5746 u63 63) u112 112) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z2302 45),(R Z7061 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3591,(R Z4857 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4874 u72 72) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1018,Z1018⟩,⟨(R u109 Z2314 109),(R (R Z7157 u44 44) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3619⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z5164 u63 63) u102 102) u127 127),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u93 Z1292 93),(R Z6134 u99 99),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2530 49),(R Z7842 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3981 u72 72)⟩,⟨⟨Z512,(R Z5342 u100 100),Z512,Z512⟩,⟨(R u29 Z1469 29),Z6436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u120 Z2871 120),Z4322⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5523 u102 102),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1787 u39 39),Z6676,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u120 Z3305 120),(R (R Z4758 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5067,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5974,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2331 45),(R (R Z7551 u44 44) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3710⟩,⟨⟨Z270,Z5209,Z270,Z270⟩,⟨Z1349,(R Z6206 u44 44),Z1349,Z1349⟩,(R u49 Z2579 49),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z556,(R Z5383 u102 102),Z556,Z556⟩,⟨(R u29 Z1501 29),(R Z6532 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u60 Z2959 60),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z920,(R (R (R Z5580 u63 63) u112 112) u127 127),Z920,Z920⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z6770 u99 99),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z3357,(R (R (R Z4783 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5093 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6016,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u45 Z2395 45),(R Z7714 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3793⟩,⟨⟨(R u103 Z341 103),(R Z5259 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1396,Z6272,Z1396,Z1396⟩,(R Z2651 u56 56),Z4133⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z5434 u102 102),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z6574 u44 44) u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2999,(R Z4536 u112 112)⟩,⟨⟨Z969,(R Z5645 u112 112),Z969,Z969⟩,⟨Z2165,(R Z6863 u44 44),Z2165,Z2165⟩,Z3455,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5126 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1204 24),(R Z6066 u99 99),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u113 Z2510 113),(R (R Z7776 u44 44) u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩,⟨⟨Z478,Z5315,Z478,Z478⟩,⟨(R u60 Z1426 60),Z6386,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u120 Z2775 120),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R Z695 u16 16),(R (R Z5463 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6634 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u24 Z995 24),(R Z5718 u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2225,(R Z6991 u64 64),Z2225,Z2225⟩,Z3505,(R Z4838 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1025,Z1025⟩,⟨(R u109 Z2318 109),(R (R Z7277 u44 44) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3635⟩,⟨⟨(R u65 Z227 65),(R (R Z5182 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z6148,Z1307,Z1307⟩,⟨(R u113 Z2550 113),(R Z7852 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3990 u72 72)⟩,⟨⟨(R Z534 u12 12),(R (R Z5351 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1476 29),Z6496,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u120 (R u104 Z2878 104) 120),(R Z4336 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R Z6688 u64 64),Z1821,Z1821⟩,Z3319,(R (R (R Z4767 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5073,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5988,Z1095,Z1095⟩,⟨(R u45 Z2335 45),Z7582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3733⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5215,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1356 u94 94),Z6214,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u49 Z2589 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u76 Z595 76),(R (R Z5402 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1505 29),(R Z6542 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2979,(R Z4432 u100 100)⟩,⟨⟨Z924,Z5601,Z924,Z924⟩,⟨(R u45 Z2090 45),(R Z6811 u44 44),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3382,(R Z4788 u72 72)⟩⟩,⟨⟨⟨Z87,Z5102,Z87,Z87⟩,⟨(R u24 Z1158 24),Z6024,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z7725,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3800⟩,⟨⟨(R u103 Z346 103),(R (R Z5267 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1408,Z6350,Z1408,Z1408⟩,(R u49 Z2682 49),(R Z4156 u102 102)⟩,⟨⟨Z618,(R (R Z5442 u63 63) u127 127),Z618,Z618⟩,⟨(R u93 Z1591 93),(R Z6582 u99 99),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z980,(R Z5658 u112 112),Z980,Z980⟩,⟨Z2178,Z6872,Z2178,Z2178⟩,Z3462,(R Z4815 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5139 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1212 24),Z6080,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u113 Z2515 113),(R (R (R Z7781 u44 44) u64 64) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3864⟩,⟨⟨(R u76 Z486 76),Z5320,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1440,(R Z6400 u64 64),Z1440,Z1440⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z4274 u100 100)⟩,⟨⟨Z724,(R (R Z5476 u102 102) u112 112),Z724,Z724⟩,⟨Z1712,(R Z6648 u44 44),Z1712,Z1712⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4707 u63 63) u112 112) u127 127)⟩,⟨⟨Z999,(R (R (R Z5724 u63 63) u102 102) u127 127),Z999,Z999⟩,⟨(R Z2239 u99 99),(R Z7016 u44 44),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3547,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z5868 u63 63) u112 112) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2322 109),(R (R Z7363 u44 44) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3645⟩,⟨⟨Z249,Z5195,Z249,Z249⟩,⟨Z1327,Z6160,Z1327,Z1327⟩,(R u113 Z2554 113),(R Z4000 u72 72)⟩,⟨⟨(R u76 Z542 76),(R Z5358 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),Z6510,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2893,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,(R Z6712 u64 64),Z1871,Z1871⟩,Z3328,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5077,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1111 24),(R Z5996 u99 99),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2339 45),(R (R Z7598 u44 44) u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3758⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5224,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1368,Z6238,Z1368,Z1368⟩,(R u113 Z2603 113),(R (R (R Z4045 u63 63) u72 72) u127 127)⟩,⟨⟨(R u76 Z600 76),(R (R Z5417 u63 63) u127 127),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1509 29),Z6548,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2991,Z4462⟩,⟨⟨Z932,(R Z5619 u102 102),Z932,Z932⟩,⟨(R u109 Z2122 109),(R Z6830 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3412,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5106 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),Z6034,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z7740 u64 64) u99 99),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3816⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1413,(R Z6366 u99 99),Z1413,Z1413⟩,Z2731,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5452,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6590 u99 99),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z3050 u124 124) u127 127),(R Z4596 u102 102)⟩,⟨⟨Z985,(R Z5674 u102 102),Z985,Z985⟩,⟨Z2185,(R Z6900 u64 64),Z2185,Z2185⟩,Z3491,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5146,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R u24 Z1223 24) u56 56),Z6090,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u113 Z2521 113),(R Z7819 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3874⟩,⟨⟨(R u76 Z497 76),Z5327,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1445 76),(R Z6414 u99 99),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u120 (R u103 Z2816 103) 120),Z4308⟩,⟨⟨(R Z747 u16 16),(R Z5494 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,Z6658,Z1735,Z1735⟩,(R Z3182 u64 64),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z1003,(R Z5738 u112 112),Z1003,Z1003⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7025,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3582,(R Z4852 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5061,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),Z5962,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2326 109),(R Z7521 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3672⟩,⟨⟨Z262,(R Z5199 u102 102),Z262,Z262⟩,⟨Z1341,Z6190,Z1341,Z1341⟩,(R u113 Z2558 113),(R (R Z4009 u72 72) u100 100)⟩,⟨⟨(R u76 Z546 76),Z5366,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),Z6520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2939 113),(R Z4388 u102 102)⟩,⟨⟨Z904,(R Z5567 u112 112),Z904,Z904⟩,⟨Z1943,(R Z6741 u44 44),Z1943,Z1943⟩,Z3341,(R (R Z4775 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5088,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z6008,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7625,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3762⟩,⟨⟨(R Z323 u39 39),(R Z5242 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1383,(R Z6258 u99 99),Z1383,Z1383⟩,(R u113 Z2616 113),Z4124⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z5425,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1555 29),Z6560,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2995 u124 124),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z959,(R Z5633 u112 112),Z959,Z959⟩,⟨(R Z2158 u44 44),(R Z6841 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3424,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5113,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z6058,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z7753 u44 44) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3821⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5306 u63 63) u112 112) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,Z6378,Z1418,Z1418⟩,(R u120 Z2762 120),Z4211⟩,⟨⟨Z688,Z5457,Z688,Z688⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z6598 u64 64) u99 99),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u60 Z3067 60),(R (R (R Z4618 u63 63) u102 102) u127 127)⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5701 u63 63) u112 112) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2189,(R Z6964 u44 44),Z2189,Z2189⟩,Z3498,(R (R Z4829 u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5158 u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1255 29),Z6118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2525 49),(R (R Z7829 u44 44) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3879⟩,⟨⟨Z502,Z5334,Z502,Z502⟩,⟨(R u76 Z1453 76),Z6426,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z776,Z5509,Z776,Z776⟩,⟨(R (R Z1760 u100 100) u102 102),Z6666,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z3206 u94 94),(R Z4754 u72 72)⟩,⟨⟨(R u24 Z1007 24),(R (R Z5752 u63 63) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z2303 45),(R Z7121 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3613,(R (R (R Z4858 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),Z1019,Z1019⟩,⟨(R u109 Z2315 109),Z7165,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩,⟨⟨(R u1 Z195 1),Z5176,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z6136 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2531 49),Z7844,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3984 u72 72)⟩,⟨⟨Z524,Z5345,Z524,Z524⟩,⟨(R u29 Z1471 29),Z6440,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u120 (R u104 Z2872 104) 120),(R Z4332 u100 100)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z5525,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R Z1788 u39 39),Z6678,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5068 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z5978,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2332 45),(R Z7556 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3713⟩,⟨⟨Z281,Z5210,Z281,Z281⟩,⟨Z1353,(R Z6208 u44 44),Z1353,Z1353⟩,(R u49 Z2586 49),(R Z4024 u72 72)⟩,⟨⟨Z557,(R Z5388 u102 102),Z557,Z557⟩,⟨(R u29 Z1502 29),(R Z6534 u99 99),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u60 Z2962 60),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z921,(R (R Z5586 u63 63) u127 127),Z921,Z921⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6805 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3359,(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6018,Z1148,Z1148⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7716 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3794⟩,⟨⟨(R u103 Z342 103),Z5261,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1403,Z6274,Z1403,Z1403⟩,(R u120 Z2661 120),Z4134⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z5436,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z6576 u44 44) u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z3009 60),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z970,(R (R (R Z5646 u63 63) u112 112) u127 127),Z970,Z970⟩,⟨Z2174,(R Z6865 u44 44),Z2174,Z2174⟩,Z3456,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5131,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1206 24),(R Z6068 u99 99),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u113 Z2511 113),(R (R Z7777 u44 44) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩,⟨⟨(R Z480 u12 12),Z5316,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1428 60),Z6392,(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2778,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6636 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u24 Z996 24),(R Z5719 u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2236 u99 99),(R Z6994 u44 44),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3506,(R (R Z4839 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,(R (R Z5852 u63 63) u127 127),Z1029,Z1029⟩,⟨(R u109 Z2319 109),Z7285,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3639⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5186 u63 63) u112 112) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z6150,Z1321,Z1321⟩,(R u113 Z2551 113),(R Z3992 u72 72)⟩,⟨⟨(R Z536 u12 12),Z5352,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1483 29),(R Z6500 u99 99),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u120 (R u104 Z2880 104) 120),Z4364⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5536,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R Z6700 u64 64),Z1822,Z1822⟩,Z3320,(R Z4768 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5074,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5990,Z1105,Z1105⟩,⟨(R u45 Z2336 45),(R Z7587 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3735⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5216,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1358 u94 94),Z6224,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2590 49),(R Z4041 u72 72)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5407 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),(R Z6543 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2982,(R Z4436 u102 102)⟩,⟨⟨Z926,(R Z5603 u112 112),Z926,Z926⟩,⟨(R u109 Z2110 109),Z6812,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3384,(R (R Z4789 u72 72) u100 100)⟩⟩,⟨⟨⟨Z88,Z5103,Z88,Z88⟩,⟨Z1186,(R Z6026 u64 64),Z1186,Z1186⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z7731 u64 64),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3810⟩,⟨⟨(R Z347 u72 72),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,Z6358,Z1409,Z1409⟩,(R u49 Z2687 49),Z4164⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5443,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R Z6584 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z3047 u124 124) u127 127),(R Z4564 u100 100)⟩,⟨⟨Z981,Z5661,Z981,Z981⟩,⟨Z2182,(R Z6873 u64 64),Z2182,Z2182⟩,Z3463,(R (R Z4816 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5141,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1213 24),Z6082,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u113 Z2516 113),(R (R Z7786 u64 64) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3866⟩,⟨⟨(R u76 Z488 76),(R Z5322 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1441,Z6408,Z1441,Z1441⟩,(R (R Z2810 u39 39) u56 56),(R Z4276 u100 100)⟩,⟨⟨Z741,(R Z5479 u102 102),Z741,Z741⟩,⟨Z1723,(R (R Z6652 u44 44) u64 64),Z1723,Z1723⟩,Z3158,(R (R (R Z4708 u63 63) u112 112) u127 127)⟩,⟨⟨(R u24 Z1000 24),(R Z5733 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2240 u99 99),(R Z7017 u44 44),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3550,(R (R (R Z4848 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5057,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),Z5875,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2323 109),(R Z7381 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3649⟩,⟨⟨Z250,Z5196,Z250,Z250⟩,⟨Z1330,Z6180,Z1330,Z1330⟩,(R u113 Z2555 113),(R Z4001 u72 72)⟩,⟨⟨(R u76 Z543 76),Z5361,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),Z6512,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2921 113),Z4370⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5552 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1894 u39 39),(R Z6724 u44 44),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3333,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5083 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z6002 u44 44),Z1114,Z1114⟩,⟨(R u109 Z2361 109),(R Z7612 u44 44),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3759⟩,⟨⟨Z300,Z5229,Z300,Z300⟩,⟨Z1369,Z6244,Z1369,Z1369⟩,(R u113 Z2605 113),(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨(R u76 Z601 76),Z5418,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1510 29),Z6550,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2992,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z933,(R Z5623 u102 102),Z933,Z933⟩,⟨Z2136,(R Z6832 u44 44),Z2136,Z2136⟩,Z3413,(R (R (R Z4798 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),Z6038,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z7748 u44 44),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3817⟩,⟨⟨(R u24 Z365 24),Z5296,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1414,(R Z6368 u99 99),Z1414,Z1414⟩,Z2734,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5453 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1638 80),(R Z6592 u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u60 Z3054 60),(R (R Z4603 u102 102) u112 112)⟩,⟨⟨Z986,(R (R (R Z5679 u63 63) u102 102) u127 127),Z986,Z986⟩,⟨Z2186,Z6948,Z2186,Z2186⟩,Z3493,(R (R (R Z4825 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5147 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u24 Z1224 24) u56 56),Z6094,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2522,(R (R Z7822 u44 44) u64 64),Z2522,Z2522⟩,Z3875⟩,⟨⟨(R u76 Z498 76),Z5328,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1447 76),(R Z6416 u99 99),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u120 Z2817 120),(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R Z748 u16 16),(R (R Z5498 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,Z6660,Z1736,Z1736⟩,Z3183,(R Z4751 u72 72)⟩,⟨⟨Z1004,(R (R Z5742 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u45 Z2297 45),Z7029,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3585,(R Z4853 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5063 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5964,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2328 109),(R Z7524 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3674⟩,⟨⟨Z263,Z5206,Z263,Z263⟩,⟨Z1342,Z6192,Z1342,Z1342⟩,Z2575,(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R u76 Z547 76),(R Z5368 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),Z6524,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2942,(R Z4401 u112 112)⟩,⟨⟨Z906,(R (R Z5571 u63 63) u127 127),Z906,Z906⟩,⟨(R Z1946 u40 40),Z6742,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3351,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5089,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z6010,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2382,(R Z7690 u44 44),Z2382,Z2382⟩,Z3763⟩,⟨⟨(R Z324 u39 39),(R (R Z5246 u63 63) u127 127),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1388,(R Z6260 u99 99),Z1388,Z1388⟩,(R Z2626 u99 99),Z4128⟩,⟨⟨(R u76 Z606 76),(R Z5426 u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1556 29),Z6564,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2996 u124 124),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z960,(R (R Z5637 u63 63) u127 127),Z960,Z960⟩,⟨(R Z2159 u44 44),(R Z6847 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3427,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5114 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,Z6060,Z1200,Z1200⟩,⟨(R u113 Z2506 113),(R Z7758 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩,⟨⟨Z455,(R (R Z5312 u63 63) u127 127),Z455,Z455⟩,⟨(R u60 Z1420 60),Z6380,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u120 Z2764 120),(R Z4235 u112 112)⟩,⟨⟨Z689,Z5458,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6600 u64 64) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z4619 u63 63) u102 102) u127 127)⟩,⟨⟨Z991,(R (R Z5707 u63 63) u127 127),Z991,Z991⟩,⟨Z2209,(R Z6985 u44 44),Z2209,Z2209⟩,Z3500,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5159 u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1281 93),Z6120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2526 49),(R (R Z7832 u44 44) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3881⟩,⟨⟨Z503,(R Z5335 u112 112),Z503,Z503⟩,⟨(R u76 Z1456 76),Z6428,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u120 Z2867 120),Z4314⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5515,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6668,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z3207 u94 94),(R Z4755 u72 72)⟩,⟨⟨(R u24 Z1008 24),(R Z5796 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z2306 45),Z7126,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3614,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4884 u72 72) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5816 u63 63) u102 102) u127 127),Z1023,Z1023⟩,⟨(R u109 Z2316 109),(R Z7250 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3632⟩,⟨⟨(R u65 Z221 65),(R (R Z5177 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R Z6142 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2532 49),Z7846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3988 u72 72)⟩,⟨⟨Z525,(R Z5347 u112 112),Z525,Z525⟩,⟨(R u29 Z1472 29),(R Z6448 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u120 (R u104 Z2874 104) 120),(R Z4333 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5527 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,Z3317,(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5071,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z5980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2333 45),Z7559,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3716⟩,⟨⟨Z290,Z5211,Z290,Z290⟩,⟨(R Z1354 u94 94),Z6210,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u49 Z2587 49),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z564,(R (R (R Z5389 u63 63) u102 102) u127 127),Z564,Z564⟩,⟨(R u29 Z1503 29),(R Z6536 u99 99),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2965,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z922,(R Z5593 u112 112),Z922,Z922⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6807,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z3372,(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5100,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),Z6020,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2421 109),(R (R Z7717 u44 44) u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3795⟩,⟨⟨(R u103 Z344 103),Z5262,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1406,Z6278,Z1406,Z1406⟩,(R u120 Z2667 120),Z4136⟩,⟨⟨(R u76 Z611 76),(R Z5438 u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1582 93),(R Z6578 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z3041,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z971,(R (R Z5652 u63 63) u127 127),Z971,Z971⟩,⟨Z2176,(R (R Z6868 u44 44) u64 64),Z2176,Z2176⟩,Z3458,(R (R (R Z4812 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5133 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1207 24),(R Z6074 u44 44),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u113 Z2512 113),(R (R Z7778 u44 44) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3860⟩,⟨⟨(R Z481 u12 12),(R Z5317 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u60 Z1431 60),Z6394,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R Z2785 u102 102),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u80 Z710 80),(R Z5474 u102 102),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6638 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4704 u112 112)⟩,⟨⟨Z997,(R (R Z5720 u102 102) u112 112),Z997,Z997⟩,⟨(R Z2237 u99 99),(R Z7000 u64 64),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3545,(R (R Z4840 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4896 u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R (R (R Z5856 u63 63) u112 112) u127 127),Z1030,Z1030⟩,⟨(R u109 Z2320 109),(R Z7323 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3642⟩,⟨⟨Z244,(R (R Z5192 u63 63) u127 127),Z244,Z244⟩,⟨Z1322,Z6154,Z1322,Z1322⟩,(R u113 Z2552 113),(R Z3994 u72 72)⟩,⟨⟨(R u76 Z539 76),(R Z5353 u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R Z6506 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 (R u104 Z2883 104) 120),(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5537 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z6704,Z1828,Z1828⟩,Z3321,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5075,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1107 24),Z5992,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2337 45),(R Z7590 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3741⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5220,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1359 u94 94),Z6226,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2591 49),(R Z4042 u72 72)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5410 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1507 29),(R Z6544 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2989,(R Z4451 u112 112)⟩,⟨⟨Z927,Z5606,Z927,Z927⟩,⟨(R u109 Z2115 109),(R Z6817 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3385,(R (R Z4790 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5104,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R Z6028 u64 64),Z1187,Z1187⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7732 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3811⟩,⟨⟨Z354,(R Z5278 u102 102),Z354,Z354⟩,⟨Z1410,Z6360,Z1410,Z1410⟩,(R u113 Z2708 113),(R Z4172 u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5445 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1604 u127 127),(R Z6586 u99 99),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z3048 u124 124) u127 127),(R Z4584 u100 100)⟩,⟨⟨Z983,(R (R Z5662 u63 63) u127 127),Z983,Z983⟩,⟨Z2183,Z6876,Z2183,Z2183⟩,Z3488,(R Z4819 u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5142,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1215 24),Z6084,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u113 Z2518 113),(R Z7789 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3868⟩,⟨⟨Z491,Z5325,Z491,Z491⟩,⟨(R u76 Z1442 76),Z6410,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z4280 u102 102)⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5480 u63 63) u102 102) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1725,Z6654,Z1725,Z1725⟩,(R Z3179 u64 64),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u24 Z1001 24),Z5736,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2241 u99 99),(R Z7018 u44 44),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3566,(R (R Z4849 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5058,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z5954,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2324 109),(R (R Z7382 u44 44) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3651⟩,⟨⟨Z255,Z5197,Z255,Z255⟩,⟨Z1335,Z6182,Z1335,Z1335⟩,(R u113 Z2556 113),(R Z4002 u72 72)⟩,⟨⟨(R u76 Z544 76),(R (R Z5362 u63 63) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z6514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2927 113),(R Z4384 u100 100)⟩,⟨⟨Z883,(R Z5553 u102 102),Z883,Z883⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6725,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3337,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5086,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R Z6004 u44 44),Z1127,Z1127⟩,⟨(R u109 Z2362 109),(R (R Z7617 u44 44) u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3760⟩,⟨⟨Z308,(R (R Z5234 u63 63) u127 127),Z308,Z308⟩,⟨Z1370,Z6252,Z1370,Z1370⟩,(R u113 Z2612 113),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5420,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,Z6552,Z1553,Z1553⟩,(R Z2993 u124 124),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z934,(R (R (R Z5624 u63 63) u102 102) u127 127),Z934,Z934⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,Z3417,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5109,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),Z6046,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u49 Z2495 49),(R Z7749 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3818⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5297 u63 63) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1415,(R Z6374 u44 44),Z1415,Z1415⟩,Z2754,Z4197⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5454 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),(R Z6594 u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u60 Z3056 60),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z988,(R (R Z5692 u63 63) u127 127),Z988,Z988⟩,⟨Z2187,Z6957,Z2187,Z2187⟩,Z3495,(R Z4827 u72 72)⟩⟩,⟨⟨⟨Z164,(R (R Z5148 u100 100) u102 102),Z164,Z164⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z6098 u64 64),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u49 Z2523 49),(R Z7825 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3877⟩,⟨⟨(R u76 Z499 76),Z5329,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1450,(R Z6422 u44 44),Z1450,Z1450⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5502 u63 63) u112 112) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1737,Z6662,Z1737,Z1737⟩,Z3195,(R Z4752 u72 72)⟩,⟨⟨Z1005,(R Z5745 u112 112),Z1005,Z1005⟩,⟨(R u45 Z2298 45),(R Z7030 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3589,(R (R Z4854 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5064 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z5966,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2329,(R (R Z7532 u44 44) u99 99),Z2329,Z2329⟩,Z3675⟩,⟨⟨Z264,(R (R Z5207 u63 63) u127 127),Z264,Z264⟩,⟨Z1347,Z6196,Z1347,Z1347⟩,(R u49 Z2576 49),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u76 Z548 76),(R (R Z5372 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z6526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2946,(R Z4404 u112 112)⟩,⟨⟨Z907,(R Z5572 u112 112),Z907,Z907⟩,⟨(R Z1948 u40 40),(R Z6747 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3352,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5090,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6012,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 Z2383 45),(R (R Z7698 u44 44) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3764⟩,⟨⟨(R Z325 u39 39),Z5247,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1394,(R Z6268 u44 44),Z1394,Z1394⟩,Z2628,Z4130⟩,⟨⟨(R u76 Z607 76),(R (R Z5430 u63 63) u127 127),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1565 29),(R Z6566 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2997,(R Z4534 u112 112)⟩,⟨⟨Z967,(R Z5638 u112 112),Z967,Z967⟩,⟨(R Z2160 u44 44),(R (R Z6849 u44 44) u99 99),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3452,(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5121,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1202 24),Z6062,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 Z2508 113),Z7761,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3824⟩,⟨⟨Z459,Z5313,Z459,Z459⟩,⟨(R u60 Z1422 60),Z6382,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u120 Z2771 120),(R Z4236 u112 112)⟩,⟨⟨(R Z693 u16 16),(R Z5459 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6630 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4620 u63 63) u102 102) u127 127)⟩,⟨⟨Z992,(R Z5715 u100 100),Z992,Z992⟩,⟨(R Z2210 u44 44),Z6986,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3501,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5160 u102 102) u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1286 93),Z6128,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2528 49),Z7835,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3978 u72 72)⟩,⟨⟨Z504,Z5338,Z504,Z504⟩,⟨(R Z1461 u124 124),Z6430,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u120 Z2868 120),Z4316⟩,⟨⟨(R u80 Z806 80),(R Z5516 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1762 u100 100),(R Z6672 u64 64),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z3208 u94 94),(R Z4756 u72 72)⟩,⟨⟨Z1009,(R Z5800 u102 102),Z1009,Z1009⟩,⟨(R u45 Z2312 45),(R Z7130 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3615,(R (R Z4869 u72 72) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22871 ok22871)
