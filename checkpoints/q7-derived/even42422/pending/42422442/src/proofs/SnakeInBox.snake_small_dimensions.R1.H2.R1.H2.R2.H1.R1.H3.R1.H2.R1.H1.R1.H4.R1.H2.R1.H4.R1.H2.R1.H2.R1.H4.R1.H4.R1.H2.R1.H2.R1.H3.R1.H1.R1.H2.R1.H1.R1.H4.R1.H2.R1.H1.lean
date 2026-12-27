import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s28547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 8707709974640019669132) (lf 1008918479804039244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 7896026217641687826484) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 936838891976294414) (lf 16712016101) (lf 16712016101))) (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 864791188308672528) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1130504670667014152) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 13959856148) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 117658683621392) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 100067638165556) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 972885277557686299) (lf 761883) (lf 761883)) (node (lf 69826975162455) (lf 8707836071577133973542) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10773348923200854310916) (lf 1008895937198424092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912794631) (lf 139654889193596) (lf 6912794631) (lf 6912794631)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 127557845188696) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 12953444525) (lf 1135023667417153620) (lf 12953444525) (lf 12953444525)) (node (lf 1504262754990112838) (lf 9150449851752004452406) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 68727060930661) (lf 7969822180245194080270) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 1135019264605519888) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 16845471756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 7231871356900223533078) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136348821) (lf 11677491246) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 138004682899566) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077785) (lf 127555697705016) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15503581351) (lf 963864889196724268) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 9371954881531346681884) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 9127772168) (lf 7852564549) (lf 7852564549)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3539277) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 12214255632) (lf 12282388627) (lf 12282388627)) (node (lf 7718215763) (lf 9371864829330008408128) (lf 7718215763) (lf 7718215763)) (node (lf 132507057627309) (lf 972891878251495438) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516157) (lf 116558702215196) (lf 516157) (lf 516157)) (node (lf 66526426882133) (lf 1130494776001740822) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028083) (lf 936856484699471894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 13691805772) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 123158724870216) (lf 1581247) (lf 1581247)) (node (lf 9298167940976408625308) (lf 138004682162286) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1024123) (lf 118760409858116) (lf 1024123) (lf 1024123))) (node (node (lf 1908901) (lf 1008905283517022260) (lf 1908901) (lf 1908901)) (node (lf 128107132035269) (lf 9150666019036560490540) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 7969876222341210996748) (lf 7047274567) (lf 7047274567)) (lf 3293463))) (node (node (node (lf 4764803079) (lf 3277145) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 918828887084204048) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610133) (lf 9298113888429124780108) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523735147) (lf 6124994653782087483412) (lf 8523735147) (lf 8523735147))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 1564843) (lf 131952938975276) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 1130537658029604902) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040563618513108) (lf 972859990803677206) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1564823) (lf 16644595832) (lf 1564823) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 138552693194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 6124994647185017716744) (lf 15101305041) (lf 15101305041)) (node (lf 1139548160517701820) (lf 13288521798) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 59926403915789) (lf 1008911880586788928) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 8855337970971087274030) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642343) (lf 7305577264003856629774) (lf 66528037642343) (lf 66528037642343)) (lf 3260711)))) (node (node (node (node (lf 286727) (lf 3211577) (lf 286727) (lf 286727)) (node (lf 11142112669538808283150) (lf 1117004865827602499) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323533) (lf 9150449850652492824628) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 7231871352502177021966) (lf 16175145161) (lf 16175145161))) (node (node (lf 40133315338245) (lf 3178857) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424767508503) (lf 1135007169977434128) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 1130531058946473992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 202317723697256) (lf 127553281785876) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 46732801187861) (lf 136352529055760) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 138001863589956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213253971786519593046) (lf 129753513033766) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 11611185285) (lf 1134996726765027356) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044231) (lf 8855220867485170778140) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 1044949471886901256) (lf 1925283) (lf 1925283)) (node (lf 3416479) (lf 14496481368) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 16174817455) (lf 1144037461594194016) (lf 16174817455) (lf 16174817455)) (node (lf 1504262754990080014) (lf 9298059833138968330294) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 68726792233005) (lf 7305793436785970806798) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 909820592747806859) (lf 3506547) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 66524816023605) (lf 1117024657037197328) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 1130531059349127182) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 8560036930209727168534) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954862087519248530) (lf 13087703092) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564855) (lf 109964048269376) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 1130533263338471512) (lf 6241755165) (lf 6241755165)) (node (lf 13872496543863466164280) (lf 12348997688) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100617059360903) (lf 864786796906020910) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 9371756731943835041836) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 6789068428839538032652) (lf 16443580645) (lf 16443580645)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 14227767312) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 9372026958916594040896) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 13959806990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 1007677) (lf 136349911810076) (lf 1007677) (lf 1007677)) (node (lf 53332287332425) (lf 1130534358420930582) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 107762206408726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237595) (lf 14362001443) (lf 237595) (lf 237595)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 778327) (lf 138005084815476) (lf 778327) (lf 778327)) (node (lf 2089211) (lf 130855037943876) (lf 2089211) (lf 2089211))) (node (node (lf 1044936279761125512) (lf 1135014320561684532) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 7084360467899201519662) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 7969885229540465754124) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 103916265447573) (lf 810743593928343568) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 9371909876321398472788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735087) (lf 8559964871516177481748) (lf 8523735087) (lf 8523735087))) (node (node (lf 1224988445433233416) (lf 1597456) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 136904298930389) (lf 1130512370469748792) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298262528114529304756) (lf 101166076067876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843357) (lf 17046683683) (lf 1843357) (lf 1843357)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 82472499068936) (lf 942181) (lf 942181)) (node (lf 14093884496544902529086) (lf 118761215410264) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11068532865973856059404) (lf 1116998271643877440) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 9371864819434403758126) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 6789077437138304417806) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375405)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 1144026463994478659) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 9371864822732938641460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 8560036925811680657422) (lf 16040960235) (lf 16040960235))) (node (node (lf 1188989885118226438) (lf 3342697) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 93696104703966975552176150) (lf 954868679756480528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 137997837058056) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 6125057705276382412822) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182981059645083369476) (lf 139646432993296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091037) (lf 136351522422836) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 1130522267014070342) (lf 1728715) (lf 1728715)) (node (lf 113039213253971785714155574) (lf 107764488110136) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 125906229502117) (lf 1144021518205829148) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9371765730346996776988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 8707836055084459556872) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 15570223208) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 1974465) (lf 1135043456478969976) (lf 1974465) (lf 1974465)) (node (lf 132506252353737) (lf 9298122883533751631926) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057873069) (lf 8781532962685419290638) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740152582149) (lf 3162487) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416639157) (lf 1144052852273938448) (lf 12416639157) (lf 12416639157)) (node (lf 118761685926086) (lf 1130494775867523092) (lf 118761685926086) (lf 118761685926086)) (node (lf 68727329415221) (lf 747680009434742806) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832446984199) (lf 12886237248) (lf 47832446984199) (lf 47832446984199)) (node (lf 2089151) (lf 123158187999296) (lf 2089151) (lf 2089151)) (node (lf 16980386013) (lf 16846094424) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 108864805060676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1515687) (lf 1080959579020197934) (lf 1515687) (lf 1515687)) (node (lf 110514274869385) (lf 9298023798844391161900) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 7969660049559096819724) (lf 15906676933) (lf 15906676933)) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 16643981328) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 7896161336625625464904) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 118756785979406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095354028164) (lf 3506557) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1007679) (lf 98967589650476) (lf 1007679) (lf 1007679)) (node (lf 12691792317210438565960) (lf 16845668388) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104933028021) (lf 8781541974282720559126) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020038606868) (lf 15033172035) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 131955086458956) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 7231754255613330292744) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347516) (lf 1044949476047650886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745468587) (lf 963870386754863158) (lf 11745468587) (lf 11745468587)) (node (lf 7969930299079227113608) (lf 8264961095818015064110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 13959790604) (lf 16040927463) (lf 16040927463)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 1116988373152940048) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 9150666047623862812768) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735727) (lf 91269397528596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 107213926793232) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 112161863598126) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570708) (lf 1130534360702631992) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528440377399) (lf 118758262374436) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 319523) (lf 774708756574732316) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 136354475212896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114808510) (lf 15570960488) (lf 17114808510) (lf 17114808510))) (node (node (lf 130303739125925) (lf 1080973874818842696) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 8855446057362144362542) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 7969669057857863204878) (lf 136905372803303) (lf 136905372803303)) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1080980471888609364) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 9298239976024551850036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 91268994875406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 3211631) (lf 109960357789828) (lf 109960357789828)) (node (lf 855785096552530070) (lf 1144019866924613648) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65426915254295) (lf 1130504670935449612) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 7969732112650693017622) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108525670547) (lf 11544059948) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592303) (lf 109963377180726) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 138001997807686) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 1044949475108126776) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912192639614982) (lf 918828892922937388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 7896125283639350624284) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 7717937171) (lf 10469212176) (lf 7717937171) (lf 7717937171)) (node (lf 131956429430984) (lf 9372062982216054931510) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057823949) (lf 8560181040999756775438) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42333143932933) (lf 3309943) (lf 42333143932933) (lf 42333143932933)) (node (lf 16711622839) (lf 100066027552796) (lf 16711622839) (lf 16711622839)) (node (lf 118211594469526) (lf 1130534358286712852) (lf 118211594469526) (lf 118211594469526)) (node (lf 66528305913909) (lf 7969822184643240591382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044238822162438) (lf 13422362691) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 139650862661696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 1130534364192292972) (lf 14832803997) (lf 14832803997)) (node (lf 136905573990584) (lf 114362363592772) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 15637880999) (lf 918833285130903604) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906183) (lf 8265060173910305767468) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 936849886958518284) (lf 15369543845) (lf 15369543845)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 864776894657298448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 9371909869724328706120) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856897071) (lf 130851414065166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 112161729380396) (lf 1548467) (lf 1548467)) (node (lf 12691900407449987481672) (lf 138002669289510) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104664461525) (lf 1062963871335940118) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345237) (lf 16107044931) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 78074452492296) (lf 193520556818520) (lf 193520556818520)) (node (lf 139104664527037) (lf 127556637229126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15772016811) (lf 1135007172595253302) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443753096) (lf 7822284274044454305838) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 954862082686615568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 9372081032898448162936) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 107762072190996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 105564055535632) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 131953073193006) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 16845832248) (lf 778333) (lf 778333)) (node (lf 66528440148023) (lf 107763280150566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1400995) (lf 878307490923020316) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 7305793433487435923464) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 15973613678) (lf 3195139) (lf 3195139))) (node (node (lf 15906218149) (lf 954875276826345539) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323595) (lf 9298276001523035996206) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 675618017350172686) (lf 15638257865) (lf 15638257865)) (lf 3522863))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 1080976071694614604) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 9150404814656219037748) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 8560027918612425900046) (lf 15638241481) (lf 15638241481))) (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65425170178103) (lf 954863182198259728) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704470204565) (lf 1130511267736879112) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 8707836061681529323540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 123156241842192) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 1130522266879852612) (lf 778315) (lf 778315)) (node (lf 69826975162423) (lf 118758396592166) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10773348927598900822020) (lf 1080953531236483100) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 6420241642551826022428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 936857583271591944) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 129756868477016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 16174669997) (lf 1117010366271782998) (lf 16174669997) (lf 16174669997)) (node (lf 1504253957554880526) (lf 7896107283534492270646) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 68727060930637) (lf 8560117990604973473806) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 1117009263874179088) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 1130494775464869902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 7305658333195195957270) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 13087653934) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581247) (lf 136351656640566) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 1703963) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 129754720993336) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282290311) (lf 1008900885470511148) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745221) (lf 9372062967922403770396) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 78074720927756) (lf 7852564517) (lf 7852564517)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3359055) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 12885426192) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 9371900858127027437632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127590605) (lf 1044949472289554446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 499763) (lf 117658213859356) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 1130504671606538262) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320661) (lf 7969876227838769135638) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642887) (lf 14228414548) (lf 14429642887) (lf 14429642887)) (node (lf 1581245) (lf 131954818023496) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 15972810779) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 8707908145663846449220) (lf 1040507) (lf 1040507))) (node (node (lf 1515657) (lf 1008913530995081268) (lf 1515657) (lf 1515657)) (node (lf 114912455598217) (lf 9372026947921477763116) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 8560172032700990390284) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3293529) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 1116987273641295888) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449960495) (lf 6789077440436839301140) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 116561319460899) (lf 11745222791) (lf 11745222791)) (node (lf 2056383) (lf 136350985551916) (lf 2056383) (lf 2056383)) (node (lf 136904298930391) (lf 137999850324006) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298276040563618513076) (lf 118757322850326) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1564815) (lf 16912769148) (lf 1564815) (lf 1564815)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101272273) (lf 7305586267904576503816) (lf 15101272273) (lf 15101272273)) (node (lf 9335178535360133824700) (lf 1044953874765250648) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11068316684945203691532) (lf 1008913531800387648) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 9298059828740921819182) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 81373390077966) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3277113) (lf 548871) (lf 548871)) (node (lf 11142328850567594852390) (lf 1117004870861127756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 7896107282434980642868) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016073) (lf 7305658328797149446158) (lf 16712016073) (lf 16712016073))) (node (node (lf 1188959098322862084) (lf 3211625) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 65424633258023) (lf 1144014369366392848) (lf 65424633258023) (lf 65424633258023)) (node (lf 9002984002601856041108) (lf 1130533257969762312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 129752305074196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182836931262867980292) (lf 138549404860432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 13153894427) (lf 1810643) (lf 1810643)) (node (lf 113039213253971786519593014) (lf 130853024677926) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12148056197) (lf 1135014318951071772) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 9371729701549977747484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 1062963870396416008) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 9003074085033454960744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 1581229) (lf 1117024662070427760) (lf 1581229) (lf 1581229)) (node (lf 123709085556937) (lf 9371846809433940754486) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016382146554406048989228) (lf 936856484162600974) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 1405189058262908980) (lf 1144046255204073488) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 119311441748119) (lf 137998239711246) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306159701) (lf 8707610882799672016918) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087049461892) (lf 12215148598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325175) (lf 112163071557696) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1130534362850115672) (lf 8389369885) (lf 8389369885)) (node (lf 13872496542763149099064) (lf 936857587298123844) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 127005875364007) (lf 900815593925050414) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 7379517379178834346028) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 7231790286609372577804) (lf 15638241477) (lf 15638241477)) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579237) (lf 14362001424) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 9372062987713613070400) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167116) (lf 8707836058382994440206) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 516147) (lf 138548935098396) (lf 516147) (lf 516147)) (node (lf 66526963769429) (lf 1130537656955863062) (lf 66526963769429) (lf 66526963769429)) (node (lf 134706483601589) (lf 936857584211116054) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 116561923440716) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 16846323828) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 134153572876356) (lf 2056435) (lf 2056435))) (node (node (lf 1400875) (lf 1144013272338382900) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 8264952088618760306734) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 8560181039900245147660) (lf 7986798663) (lf 7986798663)) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3473755) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 819750793317302288) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 8855446078252865290324) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332567834670) (lf 8781325800401094754324) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 149534722342924) (lf 89620666875920) (lf 149534722342924) (lf 149534722342924)) (node (lf 1126004373065187498) (lf 100067235512366) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136903762026697) (lf 1130522266074546232) (lf 136903762026697) (lf 136903762026697)) (node (lf 9298276040562678857908) (lf 107763145932836) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1843393) (lf 17046986878) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 138552827412566) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 14497218648) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11068532865973856010252) (lf 1135012670153392192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 8855392014166615818286) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 7231799294908138962958) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1144026468625399884) (lf 16040452267) (lf 16040452267)) (node (lf 8117504253868195217548) (lf 9371909858729212428340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 8707610878401625505806) (lf 15906726091) (lf 15906726091))) (node (node (lf 1188989885118226436) (lf 3195245) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 101717107859607) (lf 1080969471201902608) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 16845438984) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177961) (lf 6789140491931134230550) (lf 16175177961) (lf 16175177961))) (node (node (lf 83418980840616371454885892) (lf 10940022812) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9298023808193998979228) (lf 138550545711156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 936857586492817464) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 783720904101576748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9298023790048298139676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 118756383326216) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 15838658668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660588) (lf 1144050655733727352) (lf 131954281660588) (lf 131954281660588)) (node (lf 123159329734856) (lf 8855446061760190873654) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639757) (lf 107761669537806) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957921293) (lf 3228023) (lf 24740957921293) (lf 24740957921293)) (node (lf 136901614297269) (lf 94568469331996) (lf 136901614297269) (lf 136901614297269)) (node (lf 972895731106496662) (lf 1130504671472320532) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727597867093) (lf 91269531746326) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252030384766599174) (lf 12885450816) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130533264412213352) (lf 15101304989) (lf 15101304989)) (node (lf 136904835801273) (lf 972891881875374148) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368201) (lf 1135002774548742190) (lf 1368201) (lf 1368201)) (node (lf 119311039013063) (lf 9371810775139363586092) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 81373255860236) (lf 15906676901) (lf 15906676901)) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 16912449552) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369477) (lf 8855392028460266979400) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 8781695092272004923406) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 100067101294636) (lf 417835) (lf 417835)) (node (lf 12691900407449987498068) (lf 1130504672680280102) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905641205973) (lf 891795197510860822) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020038606860) (lf 15033983072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 136353133035596) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 7305541231908302716936) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 13960265798) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 9371765740242601426990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 8560262104693537964044) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 6936804533563976614036) (lf 1135002771930857488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 9372026976508780085344) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773485231) (lf 101165002326036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 95668450738192) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 1117012018962530504) (lf 1130537659237564472) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 69827109511255) (lf 127554355527716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 352291) (lf 783715955829489692) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 138553498501216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (node (lf 140204511707326) (lf 1071986467645800556) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 130303739125901) (lf 1135017070347386952) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 9371954891426951331886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789404873) (lf 8559964868217642598414) (lf 132506789404873) (lf 132506789404873)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 16040452239) (lf 1117009266760155220) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898083468) (lf 9372080995515052818484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 7231952417295469838350) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 828762948696850582) (lf 1080973869248479248) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 65426781003847) (lf 1130512367516958732) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 8560027923010472411158) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 11543273516) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523358271) (lf 112162400469046) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 13288128539) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295513) (lf 1071971072872398904) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88859811120685952352403462) (lf 954857689941966892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9371864809538799108124) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 129751499767816) (lf 7852630117) (lf 7852630117)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 11543085072) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 8855337980866691924032) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823917) (lf 8707754993589701623822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217805837) (lf 3342711) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 105563585773596) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 1130537656821645332) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 8560117995003019984918) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033059334) (lf 13423370312) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 175926223028284) (lf 112163608428616) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229)) (node (lf 1121530463204868280) (lf 13960249412) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15637733513) (lf 954862087988478004) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125705) (lf 8265096202707324796972) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (lf 3326229))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 1116978477548142608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076869) (lf 9372026963314640552008) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523751535) (lf 134149948997646) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973575) (lf 3441023) (lf 1140973575) (lf 1140973575)) (node (lf 1548459) (lf 116559775957036) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 1130522264866586662) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 13959872534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861581) (lf 16107724912) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802136) (lf 936830095480487944) (lf 193520556802136) (lf 193520556802136)) (node (lf 1139548161054703836) (lf 129755660517446) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8633859947400709554314) (lf 1144014371850010678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 1116991671687872528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788374702) (lf 936857584076898324) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013723795) (lf 105557613084688) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 136351119769646) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 891820483057057819) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 108862791794726) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1466531) (lf 900827138327379996) (lf 1466531) (lf 1466531)) (node (lf 5839069255) (lf 139654083887216) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 936856483759947784) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 16376266868) (lf 3219847) (lf 3219847))) (node (node (lf 15906218125) (lf 954875284275494988) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 9372080992216517935150) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 6125057700878335901710) (lf 136905372803301) (lf 136905372803301)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 1080976068271767619) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 90169483231246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 1080963973643681808) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 1130512367248523272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 202317723713644) (lf 118757188632596) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 46731190509587) (lf 123158389325840) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980123837) (lf 109963242962996) (lf 16980123837) (lf 16980123837)) (node (lf 778267) (lf 1130533261996294212) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 8707908129171172032550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 1080949679992627228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 9371720694350722990108) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 108860778528776) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 130856380121176) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 1581231) (lf 1135024764781297750) (lf 1581231) (lf 1581231)) (node (lf 1504262753647902734) (lf 8855337975369133785142) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 68727060930605) (lf 828740404681048078) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 1135023662652096528) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 1130511268139532302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1126034063570387122) (lf 936839992024809494) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 810733704834072708) (lf 12080930868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114341567) (lf 138550679928886) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 1704059) (lf 6241820701) (lf 6241820701)) (node (lf 66528305946681) (lf 130854232637496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15503646887) (lf 1135001675037114412) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 9372080982320913285148) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 6051198665889813790732) (lf 6778560549) (lf 6778560549)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3408207) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 13422362640) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 8855446067257749012544) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 1062963870799069198) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 499755) (lf 123155772080156) (lf 499755) (lf 499755)) (node (lf 66526963769431) (lf 1130512368188047382) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320629) (lf 8560172038198548529174) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 136352864600136) (lf 1581241) (lf 1581241)) (node (lf 794719) (lf 15972917358) (lf 794719) (lf 794719)) (node (lf 1007731) (lf 127556503011396) (lf 1007731) (lf 1007731))) (node (node (lf 1908921) (lf 1116991674574110772) (lf 1908921) (lf 1908921)) (node (lf 128107668906181) (lf 9372062976718496792620) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 107761535320076) (lf 7986864231) (lf 7986864231)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 1135001672419213328) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 9371954907919625748556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735143) (lf 7231799298206673846292) (lf 8523735143) (lf 8523735143))) (node (node (lf 95667109314694) (lf 1335312) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466539) (lf 138550008840236) (lf 1466539) (lf 1466539)) (node (lf 136903762043081) (lf 16845684774) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040563618382004) (lf 8707908120375079010326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12751913102) (lf 16912449603) (lf 12751913102) (lf 12751913102)) (node (lf 117111747322053) (lf 123159664394326) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709823844560) (lf 936831194992132104) (lf 123709823844560) (lf 123709823844560)) (node (lf 2089087) (lf 1062968273274765400) (lf 2089087) (lf 2089087))) (node (node (lf 11068532865973856059428) (lf 1080969474624847936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772246155) (lf 9371846805035894243374) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820872) (lf 6051207674188580175886) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3309881) (lf 548883) (lf 548883)) (node (lf 11142328850567594852366) (lf 1135019269370642508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 9150485879449511854132) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063176) (lf 936839991487938574) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9740205138888510980100) (lf 3260777) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 900825483422728208) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 134150351650836) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981046450943836164) (lf 138551552344080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 13154345028) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519461942) (lf 134151559610406) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 15369412773) (lf 1144003926019784732) (lf 15369412773) (lf 15369412773)) (node (lf 963880284776317062) (lf 7896026204447548293148) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 114358337060872) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 130857453863016) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974445) (lf 1135039060579942512) (lf 1974445) (lf 1974445)) (node (lf 132505178579145) (lf 9150539923744552026166) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016824868412175078228012) (lf 7969876223440722624526) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 15944059559947) (lf 3309941) (lf 15944059559947) (lf 15944059559947)) (node (lf 1405189058732695606) (lf 1135043453861691408) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 119311441649815) (lf 16845488142) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306159669) (lf 8781397859094644441110) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 954862087519248516) (lf 12214362166) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564847) (lf 116561118134336) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 138003205767256) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 7969885260326791331908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 9297978762848117375020) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 7305577262904345001996) (lf 15638241445) (lf 15638241445)) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3342675) (lf 11074117765) (lf 11074117765)) (node (lf 31339638579221) (lf 15033171984) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 9372081002112122585152) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 8781623034677966864398) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 516139) (lf 139648446742556) (lf 516139) (lf 516139)) (node (lf 66526426865737) (lf 137998776582166) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104933028069) (lf 8560181045397803286550) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478020865789331144716) (lf 14362001475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 117661435084876) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 2056310) (lf 1040479) (lf 1040479)) (node (lf 2056427) (lf 13154304068) (lf 2056427) (lf 2056427))) (node (node (lf 3154485291) (lf 900819991971561526) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013001) (lf 9150395804158429397038) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 103915996881045) (lf 864786790262095888) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771155) (lf 9372062998708729348180) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192090799) (lf 675621315885056020) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 149534722342920) (lf 107212852920336) (lf 149534722342920) (lf 149534722342920)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 1130531062167699512) (lf 136904298930377) (lf 136904298930377)) (node (lf 69827109511283) (lf 108862657576996) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15033958556) (lf 17046683715) (lf 15033958556) (lf 15033958556)) (node (lf 117111747289221) (lf 139652339056726) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 90169080578056) (lf 843843) (lf 843843)) (node (lf 14093884496544365527102) (lf 1062977069367787624) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611234469) (lf 1144019869408149568) (lf 11611234469) (lf 11611234469)) (node (lf 59928551710733) (lf 9298113871936450363438) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196226605860044872) (lf 7305586271203111387150) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440941)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 1008922871206674499) (lf 12819226791) (lf 12819226791)) (node (lf 8707800064226900869260) (lf 8855446060660679245876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 8781397854696597929998) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3244397) (lf 13490004103) (lf 13490004103)) (node (lf 7010591510958326464662) (lf 1116998268757737488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 666609718919331852) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177937) (lf 7231862349700968775702) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182981059645553156100) (lf 10469531676) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 66528440393833) (lf 108863999754296) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9371810766343270563868) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8707908112678497615880) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 15972876398) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1144052854756982908) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 9371954895824997842998) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127639725) (lf 936857583674245134) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953526455) (lf 95667980976156) (lf 12953526455) (lf 12953526455)) (node (lf 118761685926038) (lf 1130512368053829652) (lf 118761685926038) (lf 118761685926038)) (node (lf 68727597867061) (lf 7231952421693516349462) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047976952643590) (lf 13087801408) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1441187619047702584) (lf 136352327729216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 138004279509096) (lf 14832804045) (lf 14832804045)) (node (lf 136905574121688) (lf 1044949475913433156) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1908903) (lf 1135014320159031342) (lf 1908903) (lf 1908903)) (node (lf 128107132035271) (lf 7527172396562072010796) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 17046683664) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 9150548940839411433544) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826572574827) (lf 127552879132686) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828892453707914) (lf 3359103) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 94905178124558540946620442) (lf 105564659515436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691900403601495457864) (lf 1130511269750145062) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641205941) (lf 108861718052886) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127663780156267462668) (lf 16107044899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 138552156323916) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 7969624018563054534664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 8560262136579375169606) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15772000427) (lf 1080963977066709046) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 7379562416274619760686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8707836057283482812428) (lf 15638257831) (lf 15638257831)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 819754091852234768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 9372081019704308629600) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 7305793440084505690132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570207763) (lf 107214463729680) (lf 5570207763) (lf 5570207763)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1117015867454570696) (lf 138001058283576) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511223) (lf 130852890460196) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 878297595318222876) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 139653010145376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 936849886690082824) (lf 1925349) (lf 1925349)) (node (lf 140204511707326) (lf 1099008065410072684) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12684992677) (lf 1144024269602144328) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285601153036) (lf 9150666020136072118318) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835915977) (lf 8707538820807587446798) (lf 136904835915977) (lf 136904835915977)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 1117009268907638868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5033746447) (lf 7379562420672666271798) (lf 5033746447) (lf 5033746447)) (node (lf 68727060930667) (lf 7305739393590442262542) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 855785096552431766) (lf 1135017065582231568) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003799) (lf 1130533258238197772) (lf 65426781003799) (lf 65426781003799)) (node (lf 111830139851395719213236274) (lf 8707601875600417259542) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 16845946950) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 13960151096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282355879) (lf 954857684640227372) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745223) (lf 9150548916650155622428) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 130851011411976) (lf 7315693637) (lf 7315693637)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 11677319184) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 139104396091597) (lf 8781541969884674048014) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711688377) (lf 109961632350236) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348821) (lf 137998642364436) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582389332) (lf 101165136543766) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 13691543628) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 116561655005256) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832738461) (lf 16846258284) (lf 14832738461) (lf 14832738461)) (node (lf 136904768684216) (lf 8560262135479863541828) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1515685) (lf 954870335466537012) (lf 1515685) (lf 1515685)) (node (lf 128106595147913) (lf 9371909854331165917228) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 7305793435686459179020) (lf 7449944167) (lf 7449944167)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025196665124454420) (lf 1144000075715018768) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 9372081006510169096264) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 9530425358) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3154255887) (lf 3473791) (lf 3154255887) (lf 3154255887)) (node (lf 2056381) (lf 117659287601196) (lf 2056381) (lf 2056381)) (node (lf 119311441764553) (lf 1130533259983028262) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 8560262110191096102934) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651824268) (lf 16644333688) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926090784102505085681668) (lf 131955623329876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 8707529810309797806088) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548161054703804) (lf 130855172161606) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1417261) (lf 900825489529700416) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 9298023799943902789678) (lf 630859) (lf 630859)) (node (lf 1071984270166769830) (lf 130851279847436) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 1135006070465789968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 1130485978969063432) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788341934) (lf 108861583835156) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161207443) (lf 116559171977232) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 138550143057966) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 1130512371275055172) (lf 761931) (lf 761931)) (node (lf 69826975260727) (lf 1062963872409681958) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351717) (lf 918823944650850332) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 138555109113976) (lf 6912925767) (lf 6912925767)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 1704054) (lf 3252619) (lf 3252619))) (node (node (lf 103915460010125) (lf 1008918477656555596) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 7084369478396991160372) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 7231862345302922264590) (lf 16175145189) (lf 16175145189)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 155655) (lf 155655)) (node (lf 61026049777679) (lf 1117004868713644108) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 7822284277342989189172) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712081641) (lf 6789149494732342476814) (lf 16712081641) (lf 16712081641))) (node (node (lf 40133315338247) (lf 3342691) (lf 40133315338247) (lf 40133315338247)) (node (lf 65424767508519) (lf 1116992771199516688) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 1130522262853320712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 202317723713640) (lf 8707908119275567382548) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 29139004465157) (lf 131948912074768) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685058221) (lf 112162266251316) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 1130534361507938372) (lf 680011) (lf 680011)) (node (lf 65427854778423) (lf 127554489745446) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12148121765) (lf 1080971123422527516) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 8264925057125391384604) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 972891877848842248) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 134154915053656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 1974447) (lf 1135030262339436640) (lf 1974447) (lf 1974447)) (node (lf 1504262754990112782) (lf 9150485880549023481910) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 62129722466349) (lf 101164599672846) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023607) (lf 1144030862041055248) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038389123694614) (lf 1130512367651176462) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 7969741119849947774998) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 12080144436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292335) (lf 139650191573046) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 2056400) (lf 8389369933) (lf 8389369933)) (node (lf 66527500640313) (lf 134152767569976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15503515783) (lf 1144008874291871788) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 9371729710346070769708) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 6124985642184786214924) (lf 15906709733) (lf 15906709733)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3440975) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 13690830864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 9371954901322555981888) (lf 16309199059) (lf 16309199059)) (node (lf 130307497500845) (lf 1071971070053826574) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 499739) (lf 131951865233436) (lf 499739) (lf 499739)) (node (lf 66526426882121) (lf 1130533258909286422) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664576213) (lf 882787998256103446) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 14228676692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 138551887888456) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 16846274670) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 129755526299716) (lf 2072827) (lf 2072827))) (node (node (lf 1908873) (lf 1135006073083625524) (lf 1908873) (lf 1908873)) (node (lf 119310502109321) (lf 9372080991117006307372) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 936857583540027404) (lf 7449927751) (lf 7449927751)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573461) (lf 1144008871808172048) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 9372062994310682837068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449927727) (lf 7969669061156398088212) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 548880) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 123709622493385) (lf 1130511270958104632) (lf 123709622493385) (lf 123709622493385)) (node (lf 9150688575524852891828) (lf 127553416003606) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1581213) (lf 16913031292) (lf 1581213) (lf 1581213)) (node (lf 112713432342661) (lf 131955757547606) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 8707538817509052563464) (lf 843877) (lf 843877)) (node (lf 14093884496544902529118) (lf 1071975472529522776) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11068532857727317475340) (lf 1080969471201927232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 7822338317239982850094) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282196226605860044900) (lf 6124994650483552600078) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309867)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 1144026466477916236) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 7969741115451901263886) (lf 7449976939) (lf 7449976939))) (node (node (lf 1188989884648439812) (lf 3309929) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93696104730989123407855654) (lf 918839882200645648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 1130537656016338952) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194345) (lf 9933078548) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981059645553156114) (lf 139648916504592) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16980091053) (lf 131953475846196) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 16845930564) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 936856486981173304) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413499013) (lf 1144000075715338268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 9150404801462079504412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 13959757832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 134155988795496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 16174817453) (lf 1144046257687216240) (lf 16174817453) (lf 16174817453)) (node (lf 132506252353741) (lf 9150548930943806783542) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873101) (lf 8560172033800502018062) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 15944059559941) (lf 3342709) (lf 15944059559941) (lf 15944059559941)) (node (lf 1405189058732695604) (lf 1144050653250650128) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 118211661586583) (lf 1130485979774369812) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 9002758787979561713686) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 12885426211) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 117660629778496) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 14496235547) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 8560181070686570725444) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368229) (lf 1008901984982138926) (lf 1368229) (lf 1368229)) (node (lf 128106595147973) (lf 8265006130714777223212) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 936830095748923404) (lf 16443613413) (lf 16443613413)) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 16107044880) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 9371864833728054919240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855504637150434525356) (lf 972855592757166094) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774704907278172292) (lf 3473789) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516123) (lf 95669054717996) (lf 516123) (lf 516123)) (node (lf 66526963769417) (lf 16845553686) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028053) (lf 8707754997987748134934) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 123158993305676) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 972891882009591878) (lf 2072701) (lf 2072701))) (node (node (lf 90068884478223274941366282) (lf 918834390481076278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 7084369475098456277038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 972891878117277708) (lf 6912794663) (lf 6912794663)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460773) (lf 1080959575597105168) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530389) (lf 9372062999808240975958) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 90169885884436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 149534722326536) (lf 94568939094032) (lf 149534722326536) (lf 149534722326536)) (node (lf 4362575925) (lf 109962840309806) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627905638600) (lf 1130533261190987832) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 66528440377431) (lf 13959987236) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 131956428636256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 7305658325498614562824) (lf 942147) (lf 942147)) (node (lf 140204511707326) (lf 127557308432488) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 15906218155) (lf 918844286085726280) (lf 15906218155) (lf 15906218155)) (node (lf 51132458639373) (lf 9371909855430677545006) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196226605860028488) (lf 936831195394785294) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 11745419407) (lf 1008922877850550356) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 9371954894725486215220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 747675611388231694) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 3162479) (lf 13490004101) (lf 13490004101)) (node (lf 855785096552530086) (lf 1135012667535654928) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48934106488855) (lf 1130494775330652172) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 7305649325995941199894) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 137453719142602) (lf 1130537660177088582) (lf 137453719142602) (lf 137453719142602)) (node (lf 66528440393817) (lf 972891881070067768) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10847144907794593103878) (lf 864785697394393132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 9371846795140289593372) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 127552476479496) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 16375529588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 1144052856904466556) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 9298276005921082507318) (lf 131956429430988) (lf 131956429430988)) (node (lf 130307900154029) (lf 7969885230639977381902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 3277175) (lf 42334217707533) (lf 42334217707533)) (node (lf 136902151184567) (lf 98966515908636) (lf 136902151184567) (lf 136902151184567)) (node (lf 118761685827734) (lf 1130533258775068692) (lf 118761685827734) (lf 118761685827734)) (node (lf 66528306044981) (lf 7305739397988488773654) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1252047979033059346) (lf 13423108168) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1441187619047702584) (lf 138551351017536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353237) (lf 16846225512) (lf 16980353237) (lf 16980353237)) (node (lf 136905574121656) (lf 1062963874422947908) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12416508041) (lf 1144009973803499566) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 8855337969871575646252) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 936839991353720844) (lf 16443547813) (lf 16443547813)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 783712100156669968) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 9298122893429356281928) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211047) (lf 1071934784559497230) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564861) (lf 109962706092076) (lf 1564861) (lf 1564861)) (node (lf 12691900407449987498056) (lf 1130512369261789222) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905641074869) (lf 1044949472826425366) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10537312397) (lf 16107462768) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 139651667968076) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 76974940848136) (lf 193520556818524) (lf 193520556818524)) (node (lf 114852565098911132447113276) (lf 118760544075846) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745452171) (lf 1116992774085738550) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769480) (lf 7527136368864564609070) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 864790088797028368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 9372081028500401651824) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 936856484565254164) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10134659219) (lf 100066497314832) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454554312) (lf 12348489755) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528440279095) (lf 101166210285606) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1368227) (lf 864780749122306076) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 136355548954736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 15839395948) (lf 3187075) (lf 3187075))) (node (node (lf 11611185293) (lf 954875282128011340) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 9372026949020989390894) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 8781325797102559870990) (lf 16712016103) (lf 16712016103)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 1433773) (lf 1135023665269669972) (lf 1433773) (lf 1433773)) (node (lf 7449665551) (lf 8265006136212335362102) (lf 7449665551) (lf 7449665551)) (node (lf 68726792478765) (lf 936849887092736014) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 855784546461073558) (lf 954875276826345488) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 65426780905495) (lf 137998105493516) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 6789149499130388987926) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 11678277678) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 138004548681836) (lf 6510321693) (lf 6510321693)) (node (lf 66528440164409) (lf 118759604551736) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11745419399) (lf 954870334929666092) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 9371909845535072895004) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 134149546344456) (lf 7315693605) (lf 7315693605)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 12080021520) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 891790799464349710) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1116998273120780468) (lf 112160655638556) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106603593) (lf 16845537300) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434528969722038816768052) (lf 7305793441184017317910) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 13690830915) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011896) (lf 117661166649416) (lf 175926223011896) (lf 175926223011896)) (node (lf 16980353181) (lf 1130537662861443182) (lf 16980353181) (lf 16980353181)) (node (lf 1121530463204868280) (lf 8707836088069808390212) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351817) (lf 963869287243235380) (lf 1351817) (lf 1351817)) (node (lf 119311039013061) (lf 8855446056262632734764) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 936856484028383244) (lf 7986815079) (lf 7986815079)) (lf 3277079))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 783720896249823248) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 6051207677487115059220) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961448974183116652550) (lf 3506559) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564851) (lf 123156845821996) (lf 1564851) (lf 1564851)) (node (lf 136903762043093) (lf 1130534359494672422) (lf 136903762043093) (lf 136903762043093)) (node (lf 134705544077493) (lf 8707836062781040951318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237135) (lf 16643981379) (lf 1237135) (lf 1237135)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 81372987424776) (lf 15101305049) (lf 15101305049)) (node (lf 1139548161054572732) (lf 134153707094086) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 24741897609229) (lf 918839888039215168) (lf 24741897609229) (lf 24741897609229)) (node (lf 876619) (lf 9371810776238875213870) (lf 876619) (lf 876619)) (node (lf 1908841) (lf 6124985643284297842702) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 1144013269854748688) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1130494775062216712) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696983726) (lf 1062963871201722388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 945853788350218387) (lf 116561319460880) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107757) (lf 139649654702126) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 138002669535300) (lf 1007709) (lf 1007709)) (node (lf 65428660084791) (lf 13960003622) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10773132750418740527108) (lf 918841536836894748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839052807) (lf 139654620758136) (lf 5839052807) (lf 5839052807)) (node (lf 1990887) (lf 8707745983091911983112) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8707908156658962727000) (lf 3285391) (lf 3285391))) (node (node (lf 130304812884133) (lf 1008918473160097859) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 7379517383576880857140) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 7305649321597894688782) (lf 136904835899593) (lf 136904835899593)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p28547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165c27e82d105821fb47d987568fdb0b2c281850707d60f7c38486ff0b42021c26c845f09fa0f6c1ac831d062e0c7c18a82cf058202ac030805b0fda05443e18793108610a4329876f17524062810c5311fab0c2c791c7470ec11366005800109b2404c1ae48b3918a20aa37fc08700ba017c030800b00020d7c415877b10be1bfc26b47ed88ba1c241ef83eb0a0e140c27e82cb010e017402f80610d7a1dec42f84d70fda3c242ce86ff91661c1c37f8c789e133c8c0d88f088fdb021c30d87ed0f26227c5d9c6850d12195c80647ed8c360c54165808700ba017c030805b1002210c14884290e0e194c3b7900d20421a247ea87fc8d7b0f7c1f585070a0613f416682c1010e002c00280010f4220ac060835f0b3a16940f287ed0fde1e2c3c687ff0f921af2384c3eb0a0613f416782c1010e002c00380010e12132c1ae882f0efe1edc81d903700b601845d990310e132ecc1ef83eb0a0e140c27e82cf0582021c02e806120761c24141855710e221cc3c9878910aa1f14253815108be4052822c00b00021674315904386be225445a882ca0772ecc1f583db06b20c5c18f8087015640ec5ca504190e240fe46b8854a00309748008854a07b194c3b9503b8a0613f4030805b0aae21c43c990399086409432984288e13021c8178708a06f0a94088855702a240d67f08872a06300041f580870016132c1ae88290eee225c81a850309fa0b2c02e805f206140d61ef850309fa0c7418f86f70aae19ac43b842920671e3442447eb91961faa818c291100240be3c988710aad40b67d88872a053215446b88c698930b44160808700ba018442188470f261e2c46388590eae129c22e9014972b407461f8b951882312429e842d082522ce148902d094d226e43d885a8e130c7418f82cb00ba017c030805b1002210c1488429001600042e2866b112e226c3bb877d105222cc1af835d0ad212f438450278f1621625d9c4fd17661e4c438833e8d7b0b2c043805d00be002c000902908ba16841ae9015105e1dfc45586bd0ad61bfc8138291205b216c43d8804a0530b2c160808700c2016c0058009000e00048148317063e0b3c16081512057407c60dc749062a1dc2608cc11202e306a814c45f06ba20bc418877f0f061edc3eb8111021a09643c885a503012ece27e8bb30f1a21dc19f5027810e0174030845d0b42405463c86ff094d409618a876ea0470c5c18f82cf0582021c02e806120420a0c253901508be054480f5021863a0c5c18f82cf05960b04043805d00be018402d800b000e0004148902108be0d7480a882f0dfe1dfc63c87b70b4a096408850219752407e59c901d82ce2b3280dc00b001200042d2835f03064026418886f0fad2ece04383eb09fa140c28383df2012016c03088430852195c80688a710aa0b44165805d11462ecc14184a7202a117434e8be918f140665fd8b57202f14ec20c4bfb97f6313280ac00b00020d7426a901390564046462885e9f5b0b3c16582c104ba05443e3c7ff11821f1a63cc00b001200041af85711f5a20a25d9c8a3010e0fac27e85030a0e0f7c804805b00c2210c2148657201a2004165805d00be0a445d98be98b3a1a225d9c08707d613f4281850707be402432b900d0ca61a042a784bb07b60d6418b831f062a0b4416080ab00160024000835f10521ddc43f85710d3631e430d855710e61e2446487530ede2ecc5f48b3898f3228c3444bb3882a106421c853b176631325f4cc672022313a5d9d01118f12ea60a887910f8e1e2c3ff825b17522fa41128c4097532ea4626864917652ea65fd87470c922ea45e24bfb844a2fea5d4c53b060a19243af86d11751404615e900f8c161cf23b7c7490edd403600580010b2e0d7c2f5900b90562314445500985a20b2c02e805f00c2016c00580090002132c2ab835d10e221dc41487930f1a1ddc4008843114e228c43f84290cae401c344859d0ae21bc434e87250521401e393871b05211e460598f9f01d613e427e87b10f22108a802c6b505f61d4a46ac8d50d09400e3ff88c11199400646b87fa9fff15fc2c286769ffb15cc2ba86769ff73e844684ff98cb63fc47fbc68711ab235446b889e9feb1e344514fd185fa3f427f9cfaf118d3fc63a1854d0cb61d9a7f2c2f91fc93fbe14f82e504393fb60bc817b05d51e463c8884a9f571d0c32d8faa9fd7230c4144fe987c6145a7f3c747061e19243b14fc38e823f0a7f2c7410a561ad43a94fe3903a3f8646587c49fbf3f2419b4fdd904603ac3d7c78f0f5d3f6e40e88cb0ff93f661aa83570a2d3f5e1fd85169f673ecc3444fd5919622827e9c1010d4e12227e8c52b0c4a1d527e7c23b1f9b074418382ea9f97052429581509f933ec440e4fc785522c127e2c307030e08027e1c52b0ea53f062da83749f7f1f3c33ec8c30fb519ee33d857d0cf93ef619b88258f2220923fcc7910ff13eee3bb887f0ae11fd63fa876c9f73229446e47f591ba22943fa47f391ae1fca7dbc44509113ed634287551f6722847d8c8cb11913ebe46b88d49f5b230c43f4fab863615343b68fa986763e9e46a88d710353e9618c8fa385e6052419d80b31046054c7d0c78f0f953e7e0a480b302a63e7607587ab8f8a232c3d5433f8a8a155a19ec33f05820cf27cdc1490a3e0bcc0a84f998cbe1a1a2adc3e1082115662ad84f90ab1) (q (ReplayFast.packedGroup 6 0x59c559822115691af605986bc8efb0d4c1c946bd863a1af23abd02d0aad1c261a985db07251af6112829182ce2ad212cc1770bb606b2002c3eb0a060f6c1ac831f0582021c055806100b6001412c87910d7a1c243a48359063a0c5c18a806100b61dcc329842910861e4c44f87570efa19c459583590a5e0af420c829118751df65eb82bd17a91d5e1158ad9057a2b5a384c317166208ac56f46ff9056231440446bd96ea2d245ab82bd8a5e10ac20942918c361a1212cc00507d60f6c1ac8317063e021c0558c1b04b10a0e3a4877084b31fec141400584b20f7c1f5850309fa0c7418f82d1059e0b2c160808700ba017c030805b0016001c000855310e221cc43b87930f121e3440088430f8a23244518429057a00143c881510d7a41143ab85a108c60d7c414882f0eee1dfc44b87b70cd604442e2825505211af600580070002195c7e186bd08c60d7c63c882f0d621dfc37f4005857a140c02d806109fa09642a988710f26210c214865310ee1e3445188730f1223241f583db010e02ac00283150ede0d6418b831f010e2e52002c3eb09fa0b44160800b000a00043aa86bd0c4a0d7c060882d09b322d43d142bd8a06016c03084fd04b2154c4388793108610a432988770f1a228c43987890f8a229c40083eb06b20b0405584d9057a1e441ed831d062e0c7c8128b5717f6405c324863d17851bde2de900c857b194c15e44d98ca60f7c28384fd05a20b3c16582c1010e017402f806100b6002c00380010cae0af43c881510dee1af41af84d918f220bc148869d0efe0a9435586ff8f6e044237bc3df010e002c0008bb30efa1af62cb8be8857b0c5c18f9025203d097615e8b7e84b30f7c1f585070a0613f416882c1010e018402d870904ba096435e87fd0f22411437f8755063a0c7c16782cb0582017402f806100b6002c00088c711a21e4c3c7880110861f2c148842902a21bdc22f866b06ba3fac44b46ff8a0e140c27e82d1059e0b0402e8061000e000438f8725054a1d4c46388d10f261e3c42a87cb0dfd1ff604384fd0a06141c1f583df0e12097412c86bd07b60d640558317063e306c5ca46bd85a20b2c160805d00be1ff435e8755118e23243c987891002228480386888ffb0b4416582c100c2016c393871f0e4a1d4c46388c90f261e2442188a7114210a434e86890cae167463c47fb8ff614bc209842b187e059c5cb47fba03a311a3f6c8d710851ca644e87b6855f22d444a42598156021c18f835907b60fac384825918362d5c3948c75055e405a394c52f082610ac2178c5a855f31d431e8c7284b3097438483eb00c2016c12c87270e3e0a9439482ae8f4314bc20942af862e0c7c157901e8e530f7c160808700c2016c00580010f221ca4344859d0efb410c31647298a0e140c27e82cf0582017403080070002227c45087930f1221543e286ff894e1ca40a842af862a1d2437f8793113e40f4343425984ba1c241ef83eb0a0e140c27e82cb010e1af415782cf05960b0402e805f00c2002c00082590522200440287930f1e1f0c42d8151094e117c1ae901309a1096616782cb0582001c00087170e361be426c86890b4a22843c487c50ffa054412c872988be044426890110f691af602e805f00c2016c00580010b3a0d7c415877b10be13641488801100620143c9878b0f1e22f4423885b0852129c34184d108ba1ca226cc6f10dee31e2157c317063e40aa141cc6502d22e6a12ec70907be0fac283850309fa0c7418f82d10582021c26c86bd08ba0a0c12e877d0f26231c3a9808707d61c2426c845f058213f4167831f063a140c28383df0d7a0a0c12e877d0f261f0c0a882ae8efb0174030805b0016000442188550852129c26b885d10be1ddc3bd8897105619ac2b3835e855f0b04165831707be1c2435e82830fda0fac2838503063e0c54043805d00c2016c80f87490dfe1e4c3f482af0ef6217c26b84a710b21e2c423903d08510abe16682c10016001400087a084bb1af4141808707d61c2426c845d08be0f7c283850309fa0c5c0058009000a00043fd825d0b3a18941af882b105a20c43bd877d0f0620243d187d7055e03040c08fac84bb021c26c845d08be0b4416582c100ba018402d87571892231c46684290f261e2c32b8855114e1ffc253869d04b91fee04382c105960b4418b85030a0e0fac1ef87090d7a0a0c3fd87ed17651fee26c845d08be0174030805b113e22843c987891086215445387fd0852129c34e865704bb135c63c88630b4a1e0c12e880d055d1fb604383eb09b2117422f85070a060174030800b000216741af882b105a1dec3be880910be225415784d70c5a129c0f090008f431e8441580c106be16940f246ff8a0640e235ec08707d61c2426c845f07be141c28184fd063a0c7c16882cf059a0b2c160806100b6001400086ff0ace16742d085a50fda1af43ab88c7119e23443c9878d0f1e210c3f787cb085207940a8866b0182225c461879e8d7b1fb416585030a0e0fac1ef87090dfe16942d0808709b2117c27e83db06b20c7418b831f059e0b04055806100b6306c3fd877b0d7a3eb45d48c1117f60c2c3a390170eba1b4463347fb85961bfc2d0859d0ace0c7418f805f00c2016c44c866b08523c2442188470f261e2c3e187fb1006216481147ed8596140c28383eb07be1c2437f85a10b3a) (ReplayFast.packedGroup 6 0x111428b4403800a1bdc13f808700c2016c02c8009000205dc20181ad0ae615f42dd85d502be38a471f8e39035e06c46ff8e1d0b321c742f5888b0ef61f440c081dd03c238ec423c4050d2a193a201c0050dee02ac030805b02be38a402d8061108e100c6084847877e158c423440380b6018410c8e3d041e0d440bb80591c6e100c28880fd015200b402988971bc1100e030805b080606d471c440380b6018471b8403043238f465380870a2e0fdc11381af112e10dc6ff8de10f2603dc029824902d2049244bc08700c2016c0da81af1c7237fc43fc2510f25100e2b08403044e10da3c9c009000216f4393859910fd001637b827f00be016c02c800504b21e4c13f825902be3824651882d87560d4c424838d0ae615f425787750a2e0fdc1f3801306e51dd62b084030865001637b808700be016c00287750f27057c70647758156057c7048ca3075624dc113821f112e2d0c56b80b3016e2af459d84051c2618940f08b471bf60c442dc805503260574138876289af101434a8434800b1bdc043805b0bb6001410a8219042e06d40d781b11c8e38ac70f8e431c0216642de8227044a017c02d80590012000442483ad1c821e4c39385eb11161dec3e88b970305001602c85db0dee016c0af81b5109200141d58e2e800b01642ed805b010e1bdc0af81b1035e089c1128219042a0d4c002806100120004415884907260eac2488e2d1c62329470d8dfd0eea1c9c2de85990bd6222c446877b0efe1f44430818309ae0a8c59c882d166522b63c188ac912f1584201843a90ff17ac0c1886397aa222a402c3ab10911ede2dc805506e519ae2e2800b0012164c341860f0bd622243bb887f112e15c437e866a8def09fc043805d00be018402c880510c62fa41ac80ab00ba017c02d805904b23a946f380e5014e1bdc7538563076610e421982310d2a106429e816c8def017c02c825900ba3a945ca8ea90b2e021c005800900021bdc74f83450f6e3ab42eb86910cf208cc30881bd03ba3aac74883f1030240241af47b590de20c237bc05d00be01647528b951d52021c3da8e610dee3ab42eb86910cf2184475583f10d7a3ac23dac05f00ba01647528b951d521c9c1a9808708be04343da84911d5a175c1c94863900a09fc043805f00c2016c02c815f17f6382c0bb81ad0bb217540d781b11c7e38f471c8dff10c638725fdc27f100a01640af8259114d2fa67518177035a17642ea81af03623b4c7688ecd1d2e218c75b410d88be001c000810c97ab23143e848638e3a1f62402c27f044a021c02e805f00c2016c02c880510aa218c5ca882b17d2379c6f98df1043237dc0d781b11bca2f546f44be980ba017c10d82171d5a3aa43db8ea69057158c1d988468f6f021c02e805f0f6e398437b8e9f10561f640de8e9090571c4c39082bf04d63aba37bc08700ba017c39387b50dee1f6422e83f11d223abc755817500a216cc0fc827103251ede2de8597010e017402f800b000e000422f87b506c23a7c415882f0ef61dfc44587b70bd604443898249057d20161ac805f00c2016c042805902be201471a8e0d06a6176c4248393036a12b41ec480582be017c030805b100a382c10c8e3d17d2158c42383cb1c722fec608c1b11c392fee02f806100b6382c0438e3f0e3a1f640d78dfe97d3017c030805b1c16021c71b81b5035e06c471c8dff1c3a2f5639387d8900b01641a98805176712b41d9838c900b057c112808700b620144534ba987d20fc42f58e13111a1a543bf843710c2153c26b480580b22e540af82150432089c10f81af0362228c5d488051c9a3884727871d0ded2ea67018ca91ca6388c80d8775172f0a8c59c865b16652e561da88bd8ba62122453c05f00b63862451c3e9016a02dc21b816915652266028827102551f662de85970012000437b85eb016e22440c087878f0e1f623ddc7870f75225610a820f05d51ed600580010b2e16f439387b490bf165c3dac5eb20160d82086c4d5202a217c46280b50f6a0432431cded042e3a8a402c6bd1cae2014712485b86a60e3242acdef042e3a92424c353071d1ff61a987fc908f089c21c484584ca16dc35086e8908716cc327482d8a8e1d0c32d84290eda20367dc8848900b1c9c37b478d8c2219da35ec71b0b7e4032002c08700ba017c030805b000a1af418e8317063e0c543c647ff842e37aa3c6c78d10091ff62ed838e8f1b2bb459c80b70f1a2ca459587fd02ca085c75283ab1d451ff60af87931c6a382c20281af1c7607846ff47938e920eac3fe8e0c8f1b2ce43a4878d02be1ff4704478d82ca085c75046bd8d7a0c741128792800b0c7418b878d000a1ffc402caed043e2b523ffc0b30ff705a455d40058f1a00143c8c14b02d91e3e42188d710e100163c68005063a0c5c18f80870156018402d879107de2cc42a2878e8f232ce4576831500ba017c030805b00b2002c0038001126a2cc40b68b2b12621e44596835d105e1dfc3db810d0ff605943ff8ddf01ee047c01681d710070f8c05447ff8e921ff610c87748ff7057c07082171cc21f2e08f811900591e360b5878c8f8b1614371478d80b60184002878c8f2708ac567479185a20b3c2a285190846210c42287930f1221c4433855308a614223c6c6bd0f221e323d1c535090d1e4618e822515ee151428f878f884640bc421478d863a))) (q (q (ReplayFast.packedGroup 6 0x170c034819887170d4c1c54def82e203cc14281991bdb04e46f5c7e10f7f22743df46eb80f60e3a13ec18b024609e613e82d904f11b9607b81248aef1bac2bb86e48ee70b7416b87729bd31d0429380b70ee218a40f488cf0fdf22943f747f1904e1fc26f3c5c10bd537962dc819288e711cc28b4de1813e033a6efc5b50dc532a61a885b90326045c090802d018a0dda653c3270529329606e865f1c8d1fd610687430fe931e640c8890830305bc01d81e1030131d6090827698e7027c0694c6781ca074c04f820098cb0d44296852f06ed31263118f76902f238416a8827102d30fe37c86f3164d30ee22386a4983705e40e9802c98230a1c0cc4bfb803e163a5f4c34b00da0e0a455c7d5113a22aa5d9c1770bb2163a3cac67d0f292ea607e84ab089d2e5e5cb8a7d0d6629e25cbc6b50d722a92466c08d0fa31f444628796919319f44444835906a230c3ca485188ca23344608850917f1d047da48b186a20f1c024837491470f14306487f86320cda3c4c8c90f1221cc2aa478b8f1622fa1afc34906bd217e01d80431b5521563e7882d918620d2405c16f03011d463a08750901301c404c48078ba2183234fc74b0d3d1f6e0f782ea8d3f1a7c28b47d984a2166401f81828f73165c1d185ea8f270aac3ed88c3100d1e0e36e875e8eff03dc093477b87ba146c1f940d786621dca06ac0d50026035a35ec6bd0aa91de629a836508251dde18c88088db31b64363858e8eeb1d0c37987668ee30bfc31487548ec30bd428e85430dff155c35ec33b0c2321e443d882289ab1d24192877088ff1d1c29b86cf0ec511c63a483250ee50e4e29d8760825b196c7bc412982520054096438d80a60dc2156c797001e1dec3bc42198c2e0f9a10ac5570eda06b67d78870821b16ac1b740a58b320602002c1ad00ba00140308ed4810f0cac3b74005835a01740028eda80131e0c3dc400580be00140d6805d1d6500160d6805d00b2176c00281b503620852002c0090bb606b4043805d00b6016410c81b5000a37dc6f98691109219e41d983ab0c2237e46f88deb1bea0fc435e400580b2176c02d805d035a002410c81b1035e06d412c8353000a021c1c9884901ca12441d983ab02c6004c01180a508e20ab47318eb5021a3ae2156c471055a3a6c76e8ec50dfe39a2156c47109220ab474c8ee1071a399a156c491053211c416c82ad1d2a3b1c732838d8b7e1dd412882aa855b02ac0868e6b1cda1a4435e88a30cf218441004219842e08646fb40098bb606b402e8059036a06c4004821590920ecc7738ebd0e4e3b8a004c215036206bc0da81ad000a021c02e805b001200041c68df31bca37a42de85990bd6222c446877b0efe1f444058181055a07740f0833304661a546fa438d80b2176c0d881af036a06b4043805d10920eac1c68eb51d761f64749438d80b2085407280230026058c2ed884907560ecc1a98393036206bc0da8259035a0014043805d071a3a6c76e8ec50dfe39a4238c299096a08ec222812a871b12440d6808700ba0e3476187d91d310e362de8471071a3a542cc87930bd6092444684d502550e362de882d071a11440b4812688e311c4732887f1d2911c608687d91cbd0e362de900d0fb20fa41f88b971d3906b6030805b071a06b45f4429388e211fc28b41ad871a06b402f80611df506b61c6806100b601640bb815f0eee38f410c85d9036a06b471c82931c3a38fc2df871d10a91dde1c6806100b6057c3bb81b51c7206c471f871d1c391dde1c6806100b6057c3bb81b51c7216f442ac06100b606d471c8005010e002400081af036237fc70e85990bd6222c446877b0efe1f444058181055a07740f0833304661a5471d4777833a0e34030805b02be00140438b231632182c0d78227043e38e46ff8b2115a61f6434180b71c5238ec2028b1a8eeb201c40587770efe22c4446870f0ad217aa1c6c05f0eea3bfc3ba805f00b601640af838d0e26217c42a8e111752383c2b183b309e92ea638d8e1690bf12b47078e170e3e1c6c70381c51c2120b6005800110bd0e363ba805b00be057c02c8ba910aa38446518353010e20b41c98e090ae615f42dd85d7201a38541f483f10fb2384c1c68dfa9753057c02f805b0eea385c2568e0f0922328c0438059172a20b47088e090b7e165c5d486bc9677090c17548618a6a105a42ac353076a174c1c8484784760a5a415c0530255202617a833a900b2f5440444d588a21dfc43084d48eeb176c1a980590eea0e4a37fc5a50016000422f825106c21bfc15547ff81ee051a3bac059042a051412c4215800a086410a876f033a0894113821f16422c5c56986f7964e19ae1788faa89af2274405440386a62eca1c6c69503f2193a002c27f010e017402f806100b6016400480010dee00141c68ecb1bda3afc751821702ee06b42b9857d0b7617540d781b11da63b3474b8eb70b321c742f5888b0ef61f440c081dd03c2211c767438d84fe017402f805b00b20e34752885504b10e361a9827f00ba017c02d805908063a846f38cc107560e343ba88490ae6175c7568eb109ae3aac33580e50026029c59d466b80be017402c8b951d52021c101866b0e3620ac753440380ba016c02c85db04b220143ff400580c2016c002840317d3057c71a4403800a100c02f806100b6057c7054b978d2a10da59dc375112f) (ReplayFast.packedGroup 6 0x1baa1d7c3af06e53ee60f682ea9f6b0104128818290c7010c1cc818310c6379a7d9c57310911e1e419878703053eb62d2880b20120d821c7c075071d3e7e5ea81829e1301bc04c4ee18e521f5276ec21b01c93a7602183610306114474e4e258b86065a20dc05f1181105620a850d0835385e33e8e251c32008c70b4e258b9e01b433e8e25032d11de194829888df11dc23741f38d82163a0edc1f30c2a076a3f3c7ef0fcd3b4e2aa881110e53b4607b882a9d9f07642c74ecd89321c3a241c48306ed076e05081da9d972ddc2628b669d8f0cac1754ec58a621d6a761c5b10c953afe2eb877c9c5301a47144ebd902a1f0a75dc4c514953ae629784108237046c07f4eb78b2a1c8c2f54eb58b420d82756c47b06e93aa62d583729d2701247544e41847a03fa2f7c4870a22104a2f6c5971149159e2f785670bd9179644485e49c5f120c6fd4e0f80ea216a3efc71d0fbd232e03a88ca9bff0c9c7f74df79c1e38626f9c6010e5a1a942c74de986e61232403cffd100d32a67d8886c91af176c1c848cb8ba60e423edc5af0fb512067ec84808fbf170c3ef48c580be37ca3cdc3a10f3522de0ba8ca891530bf47cf48a58b863a4a451c05f1185227617f8de8910f0d44756488580be2312441c06d1c5d21ee1a58df690f301b472040a582de02923b8c7410ee11e0e3a387828eeb152c3ba486f8b56228a3fdc16b0ff505460a48150830b05bc0c2417f82de05fa0c1c16f0305054e0a4815282ab05240aa414d829205320a7c149029d0d761a4835c86c70d241b1419b82e2066a1c1c34b0705065e0b881968ed31d0c3b4476b8e861daa3b3c7430ecd21b63a08fd090d71d0480247538e821d4a3aac7410ea91db63a1876c904f0e8c6ff47cd904e1f323d8c8270f61204e43d8812907f21ec43c481990f620fa3c2c8190f091e7640c879c801f21bc007483990de20e23e0c86f0f811e9643787a4907b229441e47ad914a1eb2408c8cb10211e0646587809077232c41d481591ae2052400c8d71001219e44e88b68d3b22a434e4571910e15c2432c8850ae1213644185708a1321ac284481590ca1422409c86d0a11204643385088887213422142d5902a0b523f3c81305a91e0640882d4839f1f9c0e7400f8f02003a3c2c785001d3ace2eb838a9c3301b470c46eb86a61baa6f2c1751bc930ee3a58c3a8303167c0c04ba986ae2ea242fc03f10bd08661aa821887271d1c1c9438d86a20e32201c07f080504361a8810c8d4b1d2c35241db82f2076a1f3c35507cd064e0ba819286e30d441b8437786a20dda30cc74d0c311d7e3a3875e8ebb1d1c3ae475b8e8e1d6a1c8c3530721091e0bd8246889f0d5c22747638e8e1d8a758c3011f850dce1a8837286df0d441b740d78e92035a12cc08104b11ede1a887b69d5f14ec7f34ead880e0dca755c2e505c20a5a74ac44509613a461d18e948333170c0b88e91033137c61d888489bd701a40b88e311bd637c2754c07501313a9e03a88489bff01046ff4ea580ea3a862eb884884d316c41344e9f864e3f3a74ec24902551f9640c87e49d37011c4044e998026039274bc8c90bd13a5602087b9201637fa749c71d01223a4646485ea9cdb21cc427c8cb109d37fe1a485971bfd39ae01b808e89031a7c28b80fd089d11ce24084729cd305c4103819686c30d241b04e6782e20662714c1710b8638a2732c30b05d5398e073808c918300cc047486988f613ca42cc4a10a12216446088689cc3184c28b470981021c2263ccc790f3937d603f8df488df11bc28b4def80d237ba10ac5470429231612a87191185224e46288929cbf168423186be91870a1c3c980908f4f230c3d34ded80c203cc146849f1bda3862703c5ab1c0d395e34d8719115f1f9435f8819115d394e02480989c0f11ec703480f91ae203c16a4e238ba6388a727c45f00820442723c30704f5390e2c286789c830a1470c4e3f808e02621c7c3530ba60ef41c748ad8e1e22b43f2448f88fa13da245c48b0a16123a1bac35106e938f62ba86789c7714442584e39808a02623dec8c30f7938a6142819884d30d440278e2884bf09a412f82ea812305c40484e378c1e18aa718c0f3027137d62e98353077237d2717c34b051a37dc70c8e0f9c1e20e2716c061011d38ae02f808e9c53103c1b9440d881a0ffc28b4e238b56388a712c20301c922b640c88ba9103231444085708fb7192c32787590fb520c645688309823027c072409382e2017c048c5cd1821000604880010125388e1d7860c9c430d2401b83609c2f09fc0a34e0786a2385a388ce070c951c360ec82ea8ad71c442b5870c9c3b00dc7014e1b82e2173414681989c2f014c70b4e1982e2173c0cc4e17878a0dd270ac15700961dfa2e5c34b0b9612541c14e1381e604ca448c8910fc922d6142872304aa1e4c45a4e11802200842da847906e9383e43787e29c1b164c2f54e0b8b0a19fa255c4ab0a2d382641688889c0f16143704e038692168422e836095532aa432d8aae8ffb02043fe4e01888a12d26ffc45f06c137f62da8479116137ee1a88fc09bf30a3445a4891903222442f34df78b96127c1c1479b9bce0184447808f053b21bc3cd429b85360b7c14e47d982de1f6245ac1711be11f7e0b88287033223242f647a981be1f7c45a87a89beb12b41c84df382e2065c3ca808e9be3)) (q (ReplayFast.packedGroup 6 0x19be0be81e688ef08ec23b466d8cda19bc2c750558642415245bc055116d08563a18214a23f14ec8a54c2786aa309a812c2fd2049218e2d28862a2031b5c88050c38b6a430a83bc32120ed434e2ca91209f5b168c88f47f58a9a1fd23a2c53b21a5106e1d4841a8d3b010c7d64443869e110a0e7c7450d3905ce0b981cea26b0bf431c5037863e40da898c30b226944a61809130a04701b4811507b8a4641ea70ec3a51c393ad60208eb49d5b014c756487b80d621ea85bc2672251120e2da848291af14fc85b40818102235a6f2c0551bc9452e3a3914987ee145a8a3c51b0aad18e62948638a28b14a419c8fe30c71450e08f815ca20308ec0909100a0b30c042958fe11f62054482c8eb0994f067465350378a9640da8a0c52f085e159289fc2f10669430e1b7853d218544f629290be85ab14a416a513b8a8e1552145cfaf0eda1da4282828b101d44e62aa876b835a1daa89bc6110aad44d6368875ca2670bd482151318a56054a897c05308e641c2896c64907250b5605a815285030cc40b24209862e073419a82d505020822205c3fd0816145a895c0350b321e6a894c0f92029389602f8e249d3b22cc5ea8e9c8907014c2415127808616941b0512580e21ffa891c5d70ced1c462d78710a24316fc38a85eaa23f095c0c1511d8022212288dce11109144660de82769d2f3a5c0cb5117850a066288ac6cf0ebd40262d280432011444e02185a510152fee0108bfaa0130d7c804880aa1f30f0487c4fb58b4a3ed2888c7d10149443e1d590f89cbf0eac72f510d8eae1d5272fc4050f6d20c64188e5e9dc31a4c2d3864e8f33011c09344d98b46095c77040bd817a13643cc50ff8b6a43fa885cfbf1015442623c86e6808b011406848cd8b4a010c466880aa20f14ac1808754a20b173c6f750f58b6201241e190f4a20740241af50ff877e43fa3e2c7c50c9944061598276a1bf014486f4a5f8176297a87fc47906dd43f602986e4800300c400050fb80c20e0a87cc5b121e943de2df871b0bd543d62028372a1e7125441a50f180ba022a877c5a90e5a1832876c3f1074e0d7a718c05d1c611e0e29b830b0f0518e605d81528c5f18bc31c858ea04b146c05d8153204a436a875c5b10b5e1212874c1450969439e3a686170a2d1b6609f8143005917ce216863d0a76111426e83650be612142ad86d8a1cb151c3a181490a3e2042871c4b70972111427b50e1888a137424350df84e242ca86ec35106aa104286dc51b210d43662a3902f21af06b42aa47f5839a03743fa50d58afe15cc37347f5864219a43fa50d38c7a1062868c51f217d40be18f902ea19f147c85f90350aa943362a290cb8a3e42fc81a8556a1931564863c0eb218b1ec443e45f38be60e141e750c38b6a38bc1ba90c1819205720f5c5110969079e0f582c503cd42fe17e80b302a542f621c8414a1773cd46c4839b1ea142e629c86cf216f0c443af50898a7e422285ac2f1211542ce2db8192a1630cbc14150af887e2052856c19d053519c633890a8984f00b42c483e697ff309c60682a717fd309e15482a3184d42ae37984c0a1530cbc3b750a79f4e1daa852c1b10439428e28e886aa143073444e509f889a03fa84ec3051e45426e46b8296a133145417547f9841a1fe421350598202416284bc5270ea9205e3a186f5046e205c3b5509587ea140c2a850938cba1da2848c7f30419423e28c84cb0aa142362db85b30ec540be2a3902ea11707340f4508986223c8a3b8c5270ee1421e1ee83f4898310fc26084a4a10b1b443af5083863618ee32d854d11a906a60d48ca68c6318ec318858ea1030c6c82fc54b20bd41fe18d876aa0fb19a472c50618a9a418283dc2fb0d761d4a828c8d50d0a140c82888a0a0d30c3c8345079830e09ca83bc65d0ed941d61ed8814a0e708ec13b50718b620dd20d1c1a3052941be7e48754a0db144420b506b8a621d7a801c2fb20061d4a834c53120a5419e2da8372a0cb1fb421350639f5e1db2429c7cd10a5418632d876ca0bf1bcc3b5505d9fea1a1a82dc445096541663538276a0af0f7421350558cba2352829c63f1e45235646a876ca0a320ec1fa504f898a1562826c80d0841412e2a683dd20894126334876ca007400c12d504791b23ec443550458eda203421350438a461acc3a9503d8a9a40c281dc6b31d6140e67f987529027204c46f446d88da145a81bc7050ed540c618f902f8dea1daa815d02507e51fe63fc884aa04b20f43e4489b9136237a751c81911a135be1f38516919f233c6b1c83d07e9358603f885a9197232c6b1806d00d635826b1c8cb1ade01a46b148cb80ba017c0308ea2906b017c1cf85cf011e20d41c143bd877a232a402cfe704a62012811c5cf032d399637386e10476399280ec0f9048d0006000808ea0370cc41414eb588c63ad280cc80f0fd207a2721c57f1c8540062dc90009d3b169474e50158d42091a808c04f06e13ab61d68eaca01b16e402a83768433028c10c5007903a0ce2802c5850aea1b9a731c03100b6398a000c0050001400602a8374895312a428b4ee19dc2060a7f7c34502d922de45b80ce910f0eac4434e2f80a638ba443c04f110d0ebe2d583ae9fcf094c7f34feb80fe22f27e0c5d31f813f9e2d181829fa30f8430c4fcf84760a62402c80505553b8677081109f87158c21c4fc1876a) (ReplayFast.packedGroup 6 0xe542d291028353193c21b870d04c23c720bec32d175e278c6238c450cb6153446a8685059a0b0418f88a1183e1fac11d82b10346329c09e91bf02fa06a290ac2f103d146de18b86f50a9a429c19e5197a41e05b28c1c011024d427e13b805104e93fe67ec8bbe9e2f006c00880d296b713dc5ad8f1698e3009c00c80ce98bf0c2c36e85370ec52ee637a8ff896e314d420c851109192d6e5b88b5b099a2d0244ecfe3227d1d468cb8b308cdf19bc15891fd0cde0c9c11d81148cdf2dcc907875116620bd480d8b75236e483c3378b310ea2465c19e881b1f5e2dd417a8fab207a31c23a8c22723f919be58f920f057647f41138b31230605b417a8317067620743f58fb1040a1d44337881b1f5e427c8fe466f85ea0c24102889d18be425c3818121177202ac13c86250cdd427e81b91a912a6253c5b2909f02be1b64909c1d7018a200a908c0d302b9483e11291fca0630c6c2a683391f4e40c28fcc2f51f55427e196816501c603848d491f9005a045c84f520d89ba11148eec3650f4506a60168bbf03ae47720a0c141035119362d7864ca3f308f4173817b07d246a48fc8bbea41716cc326520984761b5436281aa8e1b1d343865207888a137429a8365090948160a0813d005945fe3a5917ea407012c0268278a4030c2c8425103a206060a44bc535112d47f680d91fca3ff059c59851a98a7a0c248d451fd840a2bdc56f87f516e947ee44d84a0a37f0c2408e91bea3ab41dc5b7519385e20cea63ac6dd18e91d463a8919294030ca48ea49fd93fa280401651f99fb214f450051f18dae14e48f851f786520a5a8fac07f028d47ce19080dd0cd215341ee87f882fb0c24055815702f9068e19481a2a2b308ec8ac51f18242479a8f7c53b0c7a1d8a8ccd1a103d12e868cc87c885170c843f9828a970f2e1c3fa8ba0a3d70c6c19d51e789be3eda8d2cfc91d61399611d91d4986b05140b2431d863a0c8461a42ad855a023a631d1a5229d081610291eb11ae087c10291eb060e14fc631826b02ba07ec8444c63840a1b6c36486dd0da247ac0c38747060e318c11d827322d6045c4a983290346306c7324c63840a318c3689197045a47ac57b91e702c60374713476f8ba21dba8f6c0dd01d547ae115816ca0a30c8432e9050a08b15348225093863a424a8f4c5810b0e19da8f3c307225a1d1c29f88d7211218d40fd87db04ce05720a7c0b5029d479618082d4a3c70c047e54bbb88961b145dd51e18732360a8efc50b02b9472e05591caa35f0c0429591aea2a714e48a951dd85d6145405450b5a16a36ea8edc44f0a2d4766190905ea3af098c17551cb9f4244a28b5c307031e04741394fc5a39631ae0388146840b0814631c22b166130ce00a814697e3011c13c41a38282068a102c333040a2dca400c4610ea51da68ad88d28a0b3eac5b74205843e0bd4116816d060e460c18d833b103620747d88c630542061c15d82b11f5620047d7831b05ea1d045f88c71186631ac81886f5024213e428287690ea60814353880f046a09ea631c16d045a0bd48c1831b067620747d8818718c531ae638913318d5318e8b580cd0a7a454c5ad85230eaa1d4c30d86a718c63f128eac1450531474e17a91d18636473e19d881b22db3ebc82447038a7245b22f2c6fd0e063eec2f251c38476064474f874b2385461e0809186a39b22ac35f51cb847a03dc13951c985ea1d4a8e3c6d111ad471631f9130a1271bd484951c384763a7c193874d035505f60be81e2a16b039c6bb4861a16a0bc43f58860a383465416a51bf831609ca8dec2e1040146ee31e8392a3730bcc16a51b79f5630ca824c54d209104560ce8296821f182c39f4003822a000c08751b5a00246ce2858511083146c60bd918aa35f1d547fd9128a35b1d340ea82ea83230c1c0c886d504e90a2e145820aa30b46140765189819a4622430c81d06750a3e0558860840b0b4c102828ea35714ac18091a502a12efe0718bbe9d473bfc76d82851e39149e3b88ea30a4d46a608e90c082fb05f413951a781ba14ac45451a59ff63ac28d1d0b523431fbc3e4519f83ee09e28cec117023a00b28cdc6e104f1465e8cb8b70a33320f48435197854e2c7a8cacfe3067531d61848c748a4f149c3149168a2df04840b64e3d8ae638f262fd097177245bc62f51938d4e1b5c3a9852318d546460c38278a31f0b9416d8ecea31b067c04a81c898c70b9416d8274977f038401647518d4e1b5c3a84bbb847e1a923a8c7510ea618942918bba906320c475a489d98c622745df43bf88320efc20b518b847a00b28abc53506ca455c24251898a7a05728c3c6a704f546163d7882298bf317c3b88bbaa307406c5ba4ecf9fda3b3c17551819fc60cf28bfc23f05d545f6890827aa2f70bac7f681d50b1d45e65fd80e4a2ef013c1bb51758046051a8b9c409086d45c68ae8684a2ab14d48aa516f8a4618943aa516d824205728b5cb6f212e2d3a33ac6750b1d45a605b9086a2cf111c2425165816e03aa8b1c1d51fa14536275914ca2c30c5c7ef515f9d620404353848aa2bb194c06b489d85ea1dc444e88d3059a456e412833aa2b30ca4175420d81ba08328abc511082145560b69153860e0484066815ca12f188c84b515189d604848a6514f8a5642fa8a6c3650915452e436852b1ff642fa0d5c58f03560a5a890c2e50401)))) (q (q (q (ReplayFast.packedGroup 6 0x174c1c5526b8ab218443f75269983e06b42ac5267854e48fe91f904e8fd30bbc3f452658a8613142aa526385f20542930c3212271211e1598846829f14a40a751518dae45425d8c2f317611d76187875ca2030c248804fad807e3eb23fbc0351ddd08263fb82089c2f01dc70b4817863e205a6f9c5f71be5443628e910ca13701fc84d525f96521324596525d863e2f3a831c54720c6155292ac4ad24a92f4e18d8319062e2f4a92dc51d0a3e262a5d8c2fd176148ce2d59232a4b311e413b52579ff61dc25e3cbc723ca2e1292ac07f0721494e00d8011019d49462ed858ea49f122424386df009e0dca926cb7f099e2d228bbc40f22ed48b69168a4480ab01541b8524b86161d8a8d3d1a711bd1dae3b58556a0c7418c43852498aaa410425152478a8e41fa922c2df05ae09d2921c54706361bfa920c559247f184419e523d80460054069523b8a7e1d8a90fc31b04292ec61808bb08e070c24381521ba43e291208dc449023508fe11f921aa4730e9c79952378a3e22a291ad00103ee1052919c04f06e93d562a385569e7b0bcc0a94f2d9e5a3cf41cd8f549e5b0e841d38f2c97cf146c28c8be6a463147428c8a20a45f0bd48f5522d89922922901d20318e54696184919d2362469254fc51b0a322a7a915c51921b148a62d58374a44f0c6c35e5225965a12f4597522386361da28fecb61097a2daa02ac05523f92e3637a8b8ca28b0bf48a251398a8e44e28edc23d05ce08fc8ed5221861246c413b827502ea4672208c53d0821487e2678a50a43b0dcc00b858e823708f408d521b8d9630ea75dc51d0a362a8223acebb14a111b623a846ca2f70c1c8bd4f4f9e9e3d8c1d08d86a43316c41b751778b6245da5dac3f11769485e2658ac096bf2d7c26284cb16b13b1e3a4823b1d8d483e2a18554a3ff16d437051fd860e013c029917c96bf2da425e8b5ea3ab153c0b651c185e20bd44d2518b86123fb48c582eaa34f20fc2ab4fc99f920cf23b4c2f50ed247227efd13305ea3f7a630c51d0a36146463051a582ba00b428580fea32f2cb42658b34a31320fc2ac518594a20a9c5204a6585e20bd45325175a30a0cf28b6c54309411b0e00d91748ce71b0c3395143a26a3f8c8c942d38a6e0b4a11ac0bb0c4e08d2896c6b90ce944662c780190325445629c8486832b406c0ca50b5a16a389a15ac01305691d7632286cd0eb93c5e2a680dd1e2d440e29b848490ff16bc374424d85ea0a8c83d8fc910fd092e0a4824b049a0552845c5f507a941261869188a0330bbc7d54ff98a720c3406391429d5708dc33a4505860a2c7a12dc2ef04b506565ba81950a0a3fe47554ef784823bda7fcc31b16de422430d863a9fbb083c0af821c9f9707ec11945059d562dcc17a85049e4b112c2584f178cd2415a705c57f1c153bde15c8ca69d5747fc0ca4da9861e44b2638c30f0d821d7a623c30f05d5311615c829696b72d6c7e54c358b6a1b9a33ac2f90cea278a32cc6590bc317843434447888e0baa619c023003a039260bc5350a2e0ffc24646a18d421b8a450c3011141090e12182968277160c2c48676826f0bbc3f740078276001c09b4c1585e64702607cfcb1d6204046194bf393c63fec83d4bd186763f8c4f14bcb8c1622f25c3c7c71f7906560ca816c963f14dc88a41958456065233ac1090ce92c36190916c8fdf0c6c3f4c2a906711f9e31e875a8f0b206c7d7905e8e8b3f7419e46b786a20d5463887448d5b102c24246438a76190a0cac16d044a0652321c6430d9a1d6a0f9c53b07261d7c319864303e518e635686b70ae10c762e9858e85a71b3c3ad42b5802203920cac19502d90a2e06c824f865230d2126c251049a1f9c0f1424b85ee0b4a11ad08b234218e20cad01b0329082e06e9164832b2b7c1188b87032a2bdc10580b1161a2dd40e680b305fa1d0c5b78c450cba23643b684f9217e1f0c1458b1e84170c745e8831f17e506563c2819516ea0c8457b4195856a02cc17e8149060a0c8c058824b182a305c5e5865d0e86073412781e920321fa411a87f30416065414b424f8c36189c1c98c0e84972dd415a8af70e8602cc17e81490162073462288d9049642fc27c91d484970c143e187c9101e1fbc12581e903c6186c1278393213a035429b81291b51311617e81491fc21fac3c0814d049e078a619c6a723cd1f1e18087c68f0b1e140b644478892111c12347858f0a2dca169c7c30f92203c3f7824b85a6092c0f1420d8ca608323c2c22518662b12083c103020e1e12619cadf234e2bda3e2c5af0f89083e1078eaa983f0c848244baf9f963ba45adc2571d61278e17c85250212054246ac317067122868f28ffb212d225618f90608f8f3f847d88fcb04aa3ac23a8c5a90dc51b4e17a8689a34a0cd233ac7c704b519ce369858e8cdf009400b80d085830d5c1a88484840b0c6c83041e585e207920f3d11904f506a6339867482fb3c5c61980d2816347f419680b1022b08ec1588114816308148fe866f241e465c113830b0e8e0cb47f6901b11ae1b44844861b0a7e1e0c36d817d040609243a8833d103a20843f58ff5035246a456f81e702ba09ac133811721be36ec17588951ff23ba410980b11dee389c79285c900ca065c3ee8b6f0d122f542cc818283cf0fa430d82490156055c204840f03ce48540e582eb04c239cc5ad8f11007e) (ReplayFast.packedGroup 6 0x27e0df8c931a3a027c67c83ab0b6616e40fc8de504924ab467288a31a9916e666e8f931a52017c1d487de8b670b7417392af075a400423c81e71bca07e466e88af1f25027e67c83ab04aa347403f870f254e175c2dc807f0b2616ec04f871d0b66179c66d888f07520a740008c97110e336204fc593254e16ec6718d411a5a017c1d487271c1a3a5c4478207053a32ac20d8001197a327c0fb809f116d16ce38e889101250eae1ac868111960eac66b8d1500be164c3418d19114a0e541d490010b6611ec23c8cb5110a345a1d5d2a70bae0eac6a086831f250eae95385d706b20eac69c8cdf0b26017c4528395075240042d992af08f232e44428d3e875716e41ac8683111a347c049888707561f8c64e9001053a00c443d8d29255e11e4457ccb7110a34ea43dc3a91c551c3e25683ad10b515a65f2865b17c1095612a8cf5037e09546408cd300be330c0e08ced05ba0b9c6fc87e30cfa0a7444485690e1e0e541d483a7074233ac6738ce9255e379492c90008e1f434c67990df118232ca2b4c1c104aa33b46698cc31bf219f444487dd1166170c0df8c81045a07e40fb8cef1932159c6738569072a0ea41d0900119d633a423c870f19e633c438a92a48ad3164c6698cc31bf219f444485c3186217a4387868319e1159e018859321d90a561f8835e84ab070469b88af05ce0b8c14a82550ace232c2b48cc119ba0a243418b208ad3159c465871d0b7e15a402f80930fc619f414e8889254a228c124887b1a26341243dc8cb1bca07dc64e8001072a0ea468f8fc31a51159e38e85bf0ad21a04116887b0ace179c1d383a10b2622346878c7b98fa3792446ccd919aa335c72f8cdc90f71c74444888d111e19f426b829d0126330402e82890556344c1248de519a90956457856905ce0b8c14a8c7b045a339443d871d0b7e017c04987df0cfa0e541d483a7074222242d985e70b22095463ec249114509563a6874b02ea09546f291190bae341a63dc87b119631f42c98cc718f6337263ec71d0b7e179c444867d18fa024c6418cde98fb31f402f88a498fb33041448b2090f71c742df8681119631f466e8cc119be164c64185eb111220b443d8c7e99070e8463fc70f19ad31f634088cb0e3a16fc02f80910cfa222463d8cc9198e38341d0870f1989232e3a68747119531ee02f80910cfa22243f1829d0e3a16fc451824918f6229404780011c1a1644017819303f207dc64e4c7b8e3a228c124805f01221f8c14e8d13072a0ea41d085b304aa1c3c6839001255e11e465c88b51a7d1c3e3a687492245095628984b919fa4004228847b08f209522d9cd111a0634ac2eb92a68ad307040df8c8918fe31f42e1871d0b6615a46488c8d0bae3214441849f18f60e7464345699bf219f444487e110ce01a4143871d0b8606fc3ef85e7072a15a42cb85950e1e320c6478499200211e46434c918e9a1d1c34086831916232e0fc920a8b6737e433e88890b8606fc3a6874b0e9205d49538c830b2e4a8c2f38c850d020d4c2c785b319161a0c33b8c8c915f07040df88cb1922338c02f8caf0b7634d46668e290fc619f414e88891a26342475b839507524004696847b08f222ba689c3a71cd532be02f83530e9a1d2c0ba92a70b1e16442db8caf1a6a33346a48723222d32be69a83a71a11232e0e081bf25624a9c65788cb1922333467192b310f238a468952b38fc60a7404780371a114ac667185bb037e232c0e08d351922333468c83a11c521f8c33e829d11123ade000808f1d6e327c0198d4903ee437c65e4c7b872a06fc6448c7d073237bc6418c7b08f64002952c5930d06179a665c65b1a8d32ee687839b192532be6488d1907363422618ccd3198633a44418cf4980311f437048af997a22d46a44255a54a22bc6608cd719623384144849f04aa3002457c71d050e30c46658caf198a165412a869b115e3862618c71d1c521f844338c31093e345c45a8cb498630a1c3a38def1862300438786b119754abe2dc8eaca55b33e438e8d4ca55712b46b047278e361c9c67a52a989ca12c2953c74d0e9605d41a885b90b1d4a962e085c319ad4036800842b201915762ae84a8a21b188c88652a38b2e0e646f346bf88ba168435f52a18b8617aa94fc25510613a5e2e18e96a4ff0c6c28e927ea53b132c28c913a8cbb197410a529585fe18948865085861614c4842410b854e2352020c0f30082042a7e6c3071f9a46b433c5293a5264a546c2529b8ffa35ca94cc7d11fcd4a5e0e08ef08f271e4c70c4be997d23d4a94acf31074a3d5a949d2931b260e6c7a05293872e0e7c6c04be99ed60de494945cf8b9e2fa2949cf3b072e3d4a455c8ab03054a462e38fbaa32b010c0c24f9ba32a3e6a853c31b0a96429c917528f9fc2478a8d3c547234e41fa946c52d09094a2e21c8f6aa51314442868484a50f2d4457080bb158d1dae2a3876aa50b14d4242528397e62cf28c1ceef1ef6094c78e517d803a460a7dbc52d09b63eda875c307030e45f2730d0eb0c961d3473052818a8e0bd418d855710e621f47d888250ea60ce435382a10e7549fe17a913b227221cc43e8fb1104a472438c8338a4fb0bd4312906f2325492e368924aa4f7196c19f92798d0a3fd443b52778c7a0b4a91fc2a9247d49d618291ba9ed31bcc7b45273a312208a938c51f147149be19991d4a4db)) (q (ReplayFast.packedGroup 6 0x3fcc89948ab86a60d4421883ce8bc314c42b2402180320e5401080990bc120ce8c488d090633cb41cf83a9074a3cba3d1c397073a35f2358c6cf06a20d5c88145e186a20d4c949434786aa0d5c2f040db81b60d1c1e686b1115e0d4c69883971a391ac61a9835506a20d5c5f485e18ac2145a22ccfbf1fcd0d1e1a384590d62036c2f0835306a23cac1d181c71ea11ac606d85e106a20e5c1ce81c71e6917862f0835306a21ac222cc7a3068e11644a94829874e478222cc3510ab221cc7f08fb108b231ea3d1c34719091ac66bd8657872e360a2f0c3a511550d1e1a389528b43495c89a43478b420d1c06d839508650d1e4a38535068e2f9425d88730ab1168606d83950296168421c822902d9168649180db12a613242ac88711f5e307c2a0d01b12dd036e06d810712a50fb622b8814820f041c1e6c5630abe349c7ec41079276232c08383cd0296006401380d10a82168445b83ec8b4315847b54541879a150445b8d311fb1150600c814b004e24ec46580d1020e0fb64fd88ff07da02d42188dd087db23fc4508a1887030d4c1a884310c120f3a083c93b020e139c602434786a20d5c3d18c1d0a81041e4a980db8a560cfc1f68941079a24ec1a3835110e221cc43b87ed1fc23ec461e8ff523c644a47589107020202ac14a86a70b42186c414883316e21054471842d143223fc8a5861d015a15144cf85e101b61ac487589bc81b716844188fbb020e195c06d83810851178650c88e3068e1aa47dd86570bc10fb61e683ed10e611667f08fb122520fc488343ed8a560cfa1e6c3cd115e24ec180852b0056008400c8351004e11641f688f110e60cfc4fe890507ba0b5447ac0b520550fb622c83ed115e0c042958a1713f615142ab88731fc20b5447f445987da22bc49d852b06ae116447a8eb111a23e8441f91e30202477419f8a1691eb0fb422c86a7128e150629a82c088b324ec1f683cd09d6251a1f6cc85115e24ec2958bf307da10b44e185450aae21cc7f08fb123c644a47589107020202ac353861b1252256c474914b21d624721f6c451115e14ac0a581490e9e1d042a088f50a8a155c43888731fc23ec48f191291d62441c22c881507da250247ac3cd115e24ec1a883571902270c5f98a1718620b02478c4eb18b50f36457852b12a60f348948fe119110f364578953079a02ac47883510a5615142ab88731f6231cc88348f1816a242445789530a560cfc05d80b5015614ac4398fe11f62478c758910710d60404353861b11e243ac47a43cd86a2343c7ec8351115e254c49d814b143a12ec1e683cb0ab236047a288731fc23ec48948eb1220e282c3918fef1e21282e0108351004e242450580e7085a38cc5158edd0d063d2250ec8af12a614ac3a785790b160d447a08c87141614d43708a1d1e96118419f903523c5282e484814b00320d4401380d1141602d46e24c8786a222bc4a9852b190e316c644c873067d321e1a88f410996251a457cc850ac222ba642c3511e75320e08091e2919710ac4654c8189da254a63fc5450aa931f618d8338919714bc46549c3920a02c44e14c7ba252441c0558c738c3610544a04961928e132c4b04c5b9fc23ec48af91e2987b3f847d891e308c63ac2602c35106ae14b46028c31890e30763538101235530161a8835725192ffe3a48fd897cb0d441ab8fe11f62478c75881010d4e1232465c35506a24374209861b118302ac8d748b788ba117c8d548af86a2343c7ec48ab86a60d441cf8f2a914b15cc2be864e8d7f168c02188ab0d7d022e073808a9123017444845e98b3217a2448c035011d223601980930f2a38b2443c2ff0c4a14743aa42958b3a0a5243dc48720ce1222402c72310091ffe02183608fbf188c69e479b89ce1592393c5b71a8d0c76701900b06390a5601e82948e1f41042a946519a6e1c546a545c38cbe19a462d45b98c1e1a0c31545b78e9a1d242eb86910ced16ce02e8d128acf1a6c94f43ab8e9a1d2c1a99250835f1474940409f835e06f404f431d8e421ee204fc09f038234da12acbff183a30141528c3c833337dc2e7418d8e9a1d2c1a9831c813f0eac04f8cf90b6606340cc80370b2e1e6a0ccc3a100c233546848093119206620c6c5b3013e33e412a818d19aa33f402f8d09012619f44448199075233fc2018d028333170c3ef8e0d0d02232c682418d8b6633e412a8597074e16dc387818d1166222c0cc418d84aa33e42d985b70e1e0e9c2cb818d053a223c0ccd2a119c5063667c85b30b6e0e9c0c685b919c23ad4658418d8b2e00dc1d3835f07d23884228825519f216cc2db870f0e9a1d1c02880f719c6017c43d819904fe04ac093818d030e19443938d1502ae159c64d4727a3ea12b4696470f874e165c17182e70b7e0a5c2f5888b111222cc33e809319ae338403f8e1d1d6a336c65884ad0ffd16de1d38597006e1d343a587470b6e1c3c2df85eb1116222444788b30cfa0a74710835f012611441f486e90316061c3288cdd0ace023c64b805b18e6328a387c5b7074e165c3a6874b02ea34641a9858f0b7617ac447829d0e1d16ce04f8cf90e961d1c389871d0e46352c2db86e108a216cc68483a71c4220cc3ce870f99c616e602f8d128b67165c687409f99ca027c1d58379254e177c67c85dd1a9a0e8403087490e3a1f7c340867b043e31ea1d5c1bf1925) (ReplayFast.packedGroup 6 0x60c124888f053a222433e85bf09760a6402f841b1cce32fc13f8e2f00a61b9439a8167057d15860e18298836f35342a08d370e3616fc14c83a91926349c03a8ea121ea1bac6a38d3d195a4a940db888919ca19f41038065032d15063a6874b0b562fec4244299813e334414c8d370b02150464985610ffa44ac68e45618532027c2a081c8875738bc65f42998b0233e404f8cd10a82324c16e82e70ac234c46a682991a9609d439c82530d3630344e288a30d7e0e7c6728d0f1a3a16ac1d54299803235342a08c930ac234c404f8cd1006a1d343a585a90532163c0c685d51a3a43cc67242999a9a15046498cf90ac234c414c8581013e33440bb8ce5050e228c4e68251074a32fc7178d0e8ac3353400c8cf9013e33442a08c93006a1d3417385130ac21cb46a58fe70f9e19f40498ce502ee37ca2b0c01919f215e414c85810a82027c3a6874b05ba0b9c2b08275181a300c4e282870512339466785d524aa163c68e85ab1975160667c87130b02353438c871f1a9615846984581a55a34da14cc6b11a6e4ab42a08c930d6234dc2c081770b1634741d5809f19a233e401a827f100a352c2da8d0f074e176c17182e70532495439e8b448d6316040bb858b1a3a0eac2ed8cf9013e33442a08c93006a0b8c17385a90b56352c6878fe70fae1ed470e8d3124aa0a622c5c5810b1606d469b458b813e33442a08c93255a44aa2c0c2e305ce0a5a2b0c09f0e960b743a382e70ac115e604f8cd10e961d1c12482531a961cb43a845618b5216043a845418a82071c69b85610af234c41d18e531a1d15e62b081c71a6e06cc672854119f2027c66882e305ce38fc65f87d90f9e19f47148ccf101200540248d0f073234742568297028d15860e38d37036633942a08cf9013e334416e82e7003a004403a80711a3a333c1cc839d10f2343c69887dd1c222f5413a87d9197e11ec09545418a8215840e38d368ac3027c668859919f2158465f87d917aa222c95692a08ac30b8c0238e3f101201bc0b2454183663392208cd0f1a7a027c66882e90a2a0b742878ca1040210640f08bb487ff111426d848486af05742438489009e16d41ff837285830b9416d82728217489459840db9eca373c1f88f32804f0bbc935402185e6042a00cc0211252245c4658019004e12ec06d82c10ac20d5c918901b248625ba1abc2f505de272200cc0270976036c1608961203625bc465830906ae14fc00c87630c36420c4ad43579196009c4b0901b12de104425d89672462182c94040db804e12ec06d854112c204841ab45418d4e232c80d86d10dae259c4b792310a8e1d5c8e440db8d4e15e42c585410ac2036c37445418af2162c2b086e281b7232c01384bb20361ac44b789670a3a488a013c027126a150418d80db123a49cc8c94019862246ec00c40db8eca24a44a0855910e23ebc48b88b701b525064b389238636151c49149298a9e009c3c849238a3a24a2482c61b2111232e01389348e470bcc63e40db804e24d44ad820512dd009e013847112de1c8c491816701b636a4110890481b7232c391898701b636a4516492382d6254c2a388cb0e46256c4a0914710e23ebc83b8221124524160b5895324b625d44bc89049317151c83b497986421972474c4cb21b1232e117872382d6254c0b3891d122e433447444118976232a1e6c6050e790d4681781ad835a423a1a3cf531ef2107c724402b864219a406e9044804f009c010c953079a0082013c351068d00660158019004e0c4429f91c7116e2c7c095921086a30d441148978868f24d42a083470ca610444a046b78a7e1b3c2c3c12b02b9160660082728823146c90f4355863e08521a8d01b0b0e160433f434792f20d541a883470d6e1a3420846b78d2225e21a3c9790d6e0d1a38ec71d0e463e4438c8f208e471c543918f288e3b3c9c7cb871d1f1d25fe18c833a92f749e42ac423585fa08d24bcd01b23d125d651b80db1321251e3139024858314e4160493b85ea425a494c2f50d79243615c90ac921310dc7b5490592ea036c4da48ff874235ea308c61106711ade6d486b691e318f484446978d2e10e2476c30f20a5214e4f1885308d1238e15486b505ea21ac80188d305963ef23c2c31b0f0922de31f908886af0d441ab911491570c440ae4847a1de07223c2c2ef0f0a1fba3efc537090d15863a3853f1fb114ce7f1815087030aec8c84353a06a15621a3c91701b6259a083c31b227103464398fb120f5011619588468043232c1c0802111c61784010c04501a20d4c010890d020e23b2068c019008a0d4c01380210fbe0d1c2b2852f01a2161c2bc864b0a5a00ac1a885331316283451080b51b7e373c22f81271b5d14ce624810712fd0d1e3a4834686a714cc5ff40458b0e160433b80210ac21f7c02289f5116e196c2998d211fb1011601080450ac20d4c1a881c707a11f7e01087de8ac3161c2c086770af21584325842b13e227d432d8d47068d15861a385870b0219dc2b0842b13e2332c4fa45618b0e160433b85610fbf28b40838169130d15866658a370fbe284a022c35106a6232c1e788ab008a0d1c3a3856117fe05ac0b48979130e26448fc898a808b0d441a988cb079e0114471c747068d01161a8835311960f3c21583d5004e052c02280db141a243405a8ca1068d232e010893a916f27cc06d897a915f))) (q (q (ReplayFast.packedGroup 6 0x160c0bb81750622235c0ae88350e62211a429cd5b1cf60e6c73b483982aa13a44a1415582d2055241ac017004a41a48dd80d282ab0554489473f92e202dc4be415591ca00a400b8125124a15ec337815505421cfc41a8377107202d449e4839924a00a400b812505421cfc0a485310e8e16340bd816b1072250c49581090a4a278c80d8a01192a36c46d587c312d6113c4a584530a2e152c83a4675885615920aac66f05f215ec00b883510a60ddc4a1893d0a42042405a8db102aa36ac0b58fe108ba24c440e867505960cd2429c5310af6005c367885309160dcc2188564906b19bc2988583002e007c6d48565085602644248879101615ec00b837502ee05d449b8943021236946d38db11a9e36b442f84bf106921e616986cf080a122a337c017004a033c6d4866e90a716242bd8b1f05a60c3c327483d8d9e479a39fc53105a61b3c274848b0e7e43e42b24839924a0a8c4984837802e00a40bd817504ea09cc36b812690631d1c1888fec9017244c402c0b312311ffe1518eaa8f4702dc05a8b848caf20c47a786570f4635e23ecc52d06ca0af42738511090d1f4e1bd842887e7130c2ac40e987ba1eb441e903301d20fcc211808506b20de41ea47cba18a03b23e2c5430c3d1ee6226813f09691e26011801d0bc91d8e82f8fa70e451d5e635801510111d46059919921a11c9e17a906f0675047e188853f023e4302378c5470a321e2483d4553897a10fc2a98e6d08d114ce17985330e451b667f08fb1181d1afe080928e8d63122487e84848ce714c42b282d30d9e3edc1ff905b00a6443a336cfe11f62478c7e9875283ff14940848852806b00d402f910b1ccd07c60f881ff05d519460ca890286c300f41b045978b2e017c6898c79254102f604e80e7017a398a326d181217d18c61878c710eba3c8c31a83aa8c5f01ec42d408b80b600c4045461f8a321552143cf1f1f120a1c78142dd887e150c251426f85ce1d1c16e809f04e61ba20fec04d03fa09bc85945f3811e31e486940939cae024a2f5c04f22ee0ddc2da87628bd3184c05183e68033006490e45e5803248822e5c01922f5170e00c91b08b8300648d245b98032462a2dbc019233916be00c920483e700640f9458f803248220d4c0190351162e00c8bbe8b030064767457d8032463a2bcc019238515c600c8630835700640d54569803219b22b0c0190db1150600c85f288b70064317441180321f2a201c01918350ef600c8bb2875700642c7402d803200b218ec34b25210a66424857d07cd06e603a8df0836f11ec768419988f620aa046c04906e101b615188d480c3170c2b4404b809606dc69b404b809634741a58299013e33440b787490a2616640308d31073a01b46a38d4d0962125438d8c5918aa0ae432d86610bca308a036c0190e961d340258d1d00c234c40368ce5176617640bb839d0bbe0a6415087470a26353425884950e36315c62a87350daa1a9c33985b518163144687845b08be400c11b82b9184501b61ce809f19a216640368d4d21ee38242e540618096347414c8d4d0ac2324c1d08061199e220c2bc4061809634742b08c930742027c66880351a9a17042cc85df069605bc3a38749037233940308de70bd21c4c32883ab0d0209fc18e8e19033234f43ee87e50de61bbc5ea857118ba187c05240618742018404f8cd1006a1704444888f0cfa20b414e8e2521f6023424880dd1c2e32b21d5c04b1a3a0e8404f8cd1006a17042cc87490756100c37c83bd21f62154405440383321bcc61543bd83ba177c32887130742027c66880350b8216641a5816f0e8e1be437890fb106e20e45ea8881111e060c30f85e9049234f434087c487571d1c3a48c5d0dea30a218ec09f19a21d343a587470b5e193437081dd08a211e434e8d0e837306c414c404b8032353414c874d0e960b8c173804b1a620c741d58d370ba637d42d58ccf0372163c672829f051a24aa1d5cd270532012c698831d013e33442cc83bd197e0eac5ea888b0fa60abc6a685b71a8e10442038403194110462df809f19a216642ef874d0e8e43fc32885e7254a1a047618d3c8807027c668859907d2101469e81e10b710ef604f8cd10b320c740258d310a2a143c756847b0b620e3469e83e9077a328420b81e103021f4c15785b90e4d0ef618e804b1a6211ec1c684071a4d0eae04f8cd1007e1d2c3a381831f5a09246a587311bbd0c760258d311a9a0a64687831d0ac2324c69381c51a6e0eac2018cce875716cc2df809f19a2169402187470f2e0a744598bd5111e1ffc0c190d30bd611441248d4b0e2615da18ecd0f053206dc69b83a70386324a0dbc1c50531012e6a682e305ce144c25d81b71a1e012c66784b509320204672829f051a308c1d183a51a6e0ef4649404b836e35340258feb1a6d012e04f8cd11a1e169402182990e961d1c2df871b07460c7474887b91a9632fc445826b01ee22cc74e87ff0096114443f8410836f06dc2e98d3707560ea42a0441b809220221d5c1b70bb6174c1d58ce5083615062b08c928757353469b871b19ca12ec17182e70a26333c25a829f09320a346178deb07561cd20dbc4bb1a9a027c66885130a8234dc2cc81b721ee222433e8581199e12d46fc808119c916062a081b705321584649841b0af306c4672441b813e33446a68d370b3243dc4458bd5006a) (ReplayFast.packedGroup 6 0x2d4176830f05aa265c3e486271ac50e4609d8155060a27a44bb802913ca19bc29883911e460c3c4cb80b31bb6189c4ef842b08c627721c8c5630276055418289e912ee19bc0148461061e0e42230c9e50b12160c2bd801f0c9e265c21584050166277442485e31b96374c1cb8dc2872304ec182897700521d1c7f68315072236a419682328723186c2c4857b0c9e277c10f89a910f20e42014c231027625dc33780290b1a277c8348997226a1f243d6868923da089c4d44029a0d204ec298817b02ea0c2c3c18f232376186c344802904e60d144cb897713be049e2948ba1226900a600b8029024d04ee337813b20d2118433c8dbb0d1246ec185858c8d1324d439f458d82aa14c42bd858d0c7a10bc8a0841522121d6a33cc13b0cde0554298857b0b1a19e42b186890c7a46ec20a875b06164422344c461067a20747f0893d2372244a33cc017027611840e18227067a206c3f685310af645042b2883508621a5434883731e461dcc949896b13de3c5c4d5446182aa20dc09d906902aa19bc3a381790d720c2c8ac432386360c644db413b8cde05543a386bf0cf204ec176830f06160cec35c881b104236ec7d78ff512321a240599061130504ee199801702f2007c0bd887905d604ec489832d0652058c1918461106e42d421580988cf31d1c0bc817b05420cf440d8faf0cf221e4175832d11ee25aa33cc33302aa05dc0bc817b05ae0c3c18582bf0cf204ec11990a502be0a7a35fc31b0cf225aa35cc029002e04940ba880b0d7236d46d9825113891ae615489248d1305d46dd8ee9123202cc0f0898322e22632231c5e31bb1118623082f30676206c7d788f7145e32944db446193ca32944d443918a5202d460a839113c90c8e1968329064505568428154860b1d1c182432385e60cec40d881d1f5e3f848dc89ad1406281c4e79093141d0a5e28e87268043289c00cc0170052008400c84db024e0a5c41c84e309b61ae42bd858d0dc23a3214bc91312c6008400c84db09c61b64150857b0b1a1b840148017024e245c14b895d1fbe0c6c42342978a56266c32688fc8033244c00c832312c61184231817702f61f64465829702ea1a244ca85a110da273c8a089d48d130bcc18b88d50d7e1a223ecc7d9106f2574153892a8fb305dc0bd88cb052f0b5c14b46d98af6005c014858d02ea049c8cd446392c60c8c01089130af6005c014858d128511864b183230042244c2bd8017005216344a18963003224a4489432382aa006441b83071226258c48c85a1127a450448e40198042244c19181550566258c495831702aa0acc15082f3002e00a42308689024e1a9c00c43238042244c2bd80170052163423186e3024a3edc191896288c7244c15084628a670514700446392c614ac472864d12320c1c3ec887912d500660aa817b02ea09ec16b828302aa0acc00c446182aa14ac179852d0dae479c36c8101103a14cc80d88d513b5006629582a105e615ec00b8029121e450400c8377024e245c4a5831b0a661a244a9846308c23d024a9c9f70b42266a4a5ca0f0b42269a487c2a10a5624ac4b58317121e1f624a1c6e3024a3edc19140198b12160c2bd858d0a5a0ffc4478431003125062928fa2926f1a541004935816602d44cc4929860e232a48ec95722962392487c307121d21b67e4886c86470c8c41c91aa922f05ec0ba8e46921f246493e8956920309ec39882728043406c0104763887e07fa010c96312d600840aa87630542244c0ba852b244648bc35fc6a7103a1afc13c48f7840a307c4d848cb82f605d444ec275183a09ca3b1c02102aa244c3b1830712c605544b587d986361f623b1c02102aa1d8c489894b113a258c18d82f30a560ce440d8faf206e26547d188f6913b28d44ed89a7121e0c5c44e914e8fb30bcc0bd81750a561a248c385328ec705dc15987d88043244c010895d02ee1d8c15087d98fb20a6a3b1c96b0636232c3b18a24919725ac18d82f302f605d429588cb0d1214cc35386b5020226fc13d83071342193448048cb86361d8a010c91305e605ec0ba88cb146a276c5198917062e0084344881d0d4e1ad47f089cb23c6040413d8307134e453c48748cb86362474391881b1f5e232c82f903d13a124764ae82a713b2274437990a6922f276c1538a329197288c81b89d691670a8c17a91610ea522ae8169264914714748e447e78a761f9a447c4db0ac9222e28e855491131474441c823107e0cfa43fc51d0ed121e63a483311fd920e641c89428fdf3e9c3f748538a7e22aa35bc01700521ada35cc3231462271c35c8a1e86470c8c4dd86b313890c8e35a86bb14350c1619183051fd920e6492810912251f660bb801f005205ec8fb81468cf316242c182830cf2035a1c8d05113d905564728853124a055443c88390542005c014814b024a0e444a1852d05ea160c00f8175067a20747f08fb10db244a48f28b5b129602ac49e87d9126e21241bd8eec82ab05544b1487990720d14498485f85460cf241cc16b02aa258c498883910a705a44894839924a05d441c8847a03625aa41cc2fb245e20747f08fb10f8e2eba41ac583003e10c4424410f8572043a33cc32f0cf10e460aa892512c62fcc489415582aa13b400b801f013220e42c184e3072213a42bd8375005204ac2b18925126e214c084891309da005c00f80990a62)) (q (ReplayFast.packedGroup 6 0x23d23bcc169122917be1b285ef0d4e455c944861b11821de247cc6a70eaa186c8ab48f782d624ca47ac54d06960d3432d842091e70d241a691b90a5223d2477c5251d7a44f2475c431120d19d61a5834d11f6241c102865b20990b162978674843b0d241a786b30a462144899420f833a0ae4193820f043900d6146803484b7037418c854504b61bfc19f82c5212221c2472c58b02c9232e41a8aec917f052c80f40a18e06048411d8309056246fc139809f22b2028445f85af023522fe11d82b1237e068c0164891856241ca447c3a707423cc243cc83509fa00aa436c80510c340d40aa484b869a0d3c40845ef8a6a46ac758810111a2472c2f742a5854e0a94581484796220a8c59a483d880a486241cc51d208e40ba2c4c0430b1120de18d82f524fe147419c871f0e4a40e49234835864220c63348214900b146c7aa47f385e2490a3d8c1cd23e51e1e781828d1dc51d667fb90608ca32c1455e81091679095e12b86508cbb1a6c38b8ecc8ca347340c14017802e1ec2318c0170c61063600b818c8b83005c2e045b7802e16da2d7c0170b5d07ce00b81f28b1f005c2c741a9802e06a22c5c0170b150e4600b83908ae3005c2b841ab802e06aa2b4c0170ad1158600b85608a83005c2a0445b802e116a208c01708210eae00b83aa805b005c0164589a24e16943c344d980d2386a1a1c2d90eb21a921a0c03f09b10c8e1779242841b02ec8d1913480533cec7b883a71b1d00866ab81e11b35005e00b820d12d600a441e8021245e208c41f8589129d00662719140802f005c00c82291261083600b867100330064010c02912c5006600c80210a9e005c472832313ca08840b3820d13050c8e00c83230042005c10f8225132e27b42a392948647008400c801710f20d0c4f2821f132e00962a29294804300640108889245e25aa010c021002e0cb400c8749004a035c329891912ae0bd428e8625117d05e6441833c804349bc00cc651002e087c014802102d200644bb899713ca23e48a589ea8043089400bc017045600a4010834102f2194432e896306460bd441a479b85ea1474921465d80420d044f6879b13ca26a42c1c3210a3a19720bcc02902f10d061a085828f37005c014822b13d5160e00b858310f20c340b645838456005a1a0c02902d605e641e8930804b0c347f64021845a005a00fc52d08621e6a00bc017003e00940108179068223e44cb89a913c205a44bb80cf0166039406e8da28683005c01283410686059c0b58fed019e26044818583134505e601088050fe605e44b98167135120160148017004a242c4f589a506820d0c0b38fed019e26242c1c0b3194105e601087f302f223e40b388ea82f31fcc2c1834302ce05e44c689710a8e4a5411889828b07008400f8025046603942c180dd01ae1a4472447f391ca153c106c017004a052c067816d06820d0c7f68805194100861068021005223cc41c89b2841b0084014820d11de20e44d2420d8052470418c833b10361fcc0e691d1041a008401491c1106d08364858a35041a035a010c029004220f44d789a3120602c419987f5145221e44188312907b05a400c4021804205a45134837906e20e628e80292382151492186ff0632264c8668831122520de28e88f301a70c64069483591120cea418c169203626dc514880b91121dda2c4c51d067d160e4f685890b06007c01289a90cfe039406e907c8ff312f435e47ef888a136c25a47d9865a05d22e1c18f0b851ec607180e1005a16bc77b4789a532224226cc0f309b11dce188923a802b005400881468e7f0bfc7e487548b1f0acc2c7426f8e9609ba16ec4bd05b907c604f81f08db314b444746bf8a6e20f235cc4db1d291ade00a878887ff14b41ff46898b4a4652192c2e1064917a620085e88cf318dc8b1466f876e3a92308c09f19a1092e17e824a8413208c10441ab864e06aa0bec6c302f9163e193858e8afb0c644304055a43201522bcc1f92469118e15391b687230acc2bc432585d215f212dc31909f213f421387f910960b148ad417b8c2215520bcc17902f61d2419282ea82eb1d1c6234029805223920adc2a3046e096a069c5450dfd00a63a380d3061e3fb41a0831501a60c3c0bc8175065a0ca401484630722080430d815a8c9f151c82a415b82b6247c4b5854720aa255a2c6c2f31f350e4619684631f960e42231c0d3061e05e40ba863f04020e46844866e805300a44e9815b145202c44e089e105de0a8c19a881b1f5e0e42182c2a1067905de17786fe82b7034c187887881a7005c0128177019e20c41a080d302b60c148dd82328723307c4d74305802e00940bb80cf065a20c20bbc029060a05dc196846282ef0c140bb802904660e448dd457b81ba48da231c83102d911861788519248505de182817687230c440b64177872216240bb817508c220c418888530652118c0e488d704d61adc15f44639dc24222230c02902d90e460148085127a253c014851b08c203bc3d6882110ee0e44418831506820cc448c91931eaa27b2230c0b712310e46182816c82ab0be416a402982d200a209dc2ef0fdd00a6182813b0cde25dc0aa80291ba1055605980b5132e36a44ef402982760c144bb802913ca055429885890b0615ec1c8860d0856277c1ee80b50a521184791861b0c9e0fd410f884113521ec48f644618a52) (ReplayFast.packedGroup 6 0x8ec159907302821adc2db88b98b16484a44ec65f04b5222e4458b64901b3c5c4068c1e911722745b58a4b04522d9c445914b04422b7244ecb6b15ea292c0b38ac3113a2d9c8a5822b15b92276117857b15b9222e0b38ac290eb0bec886485991f21d4a428c23b20b1212e334904a9027450c31380bb226a0b348d092148f830c1c0c3823b11391de618d8fa920ed03ee274914080fb03ec03e473f86360bc48e7470fa08640b4847470b86321bfa03ec07d028d1ab6334921e8c4b196c90f456d903621c4463833911161c94451434f82324772005d01b00150d362a288148017002c4b642838b6a0dba015c2d70505002e005802b0a3e0d3c1a6854721ca21cc2ab452185e647aa246c31918290da638b87528017002c01543498ac205920adcfdb02b5002e48a800b120e151c3a189450a32059c499831b0dfe155c163884b10e504ee06280c90059002e005834921722592005c34912ca257c0058349091a09a41b484bb124e059c499813b205e14cc496448d92be13144a6436992ca25b44af84cf098a24e44a684d504d224cc356896d0a7213544998747088a145c19e881b10461fb441f848d06d20f8c244893e891b0a0406c856c86d314e40a1856108220da2244c51b067d119e312873e86970bd437f434982ce24cc17a851d0e820d3c1a68545067e21c440a82cf0dfd0b761c3905a80172454483802b0016059c4918932801b14e422284888017002c4a6891502ce2594483802b122a0034499834904d2156443e8825124e04dc16e43498ab20404439884f128a0d241a7851908cd0036483802b0a4200344f3855910e21fb447a400d922a214c29f87470056241c006834b088a145c207c5e921110d2e824831b10a614fc3a385470e860d241a7834d091a1554769887310fa213c412834b0ee61a9c232881286970d241a5840f080234042548cfa801b241c18d802b0a42151c3a1834f069a0034483802b122a09a435f870f0a3623045024521922a241c0158521126623c438582690e1e146c504802713711c3e483802b0a8e2164356895e8e170c6c2a38743069e0d34006c00d1da60b1c35e448d8a321232290c547217223c400685eb11cd12362909049133a0bc418d9273067509a622285390e161b7462f81210e0609a4246470b8a7e111436e81210913137424446ad8552249a198c3311cc900ae01589508ceb113409f81171c8115be3a384450d9e11fc26f86ac8adb0d2c1a685238a8a108a290c02b001a285429089fe801b146428d89f8801700ac4a889150016146428e894512ca003416ed0b912bd00363898491203625b447581671265002e015895106960d3c005916d204e21d4907400b80162594483802b12a2150c24887430a46257c188802b12a22c7c33a400b801624b401589510a860d3c1a5870f09460a240b389031265002e16e802b12a2150c13f87790e8200ac4a8856f001a002c1a7856d069a04cc0b387c10aaa3b4c49988b910e60b1c481870b1f621c643a9470f80561c3c4a8477980561de44a842dd805625441a4834f0696148c382895f125a242c4a28851124e0c241598477025e0b7442b884f08ce119408086a720e5242e01589510a46257c2a19101124e0bec0b39227126521661a7834d0aaa216443882c9058e2052481c51d05ea2162455c51d115621aa473c349069e0d346868d0b1da521661a7834d02f60b3c1688ed29027464c4ce477986960d3c2a192488bd70c4429f85eb10a6014c24183770b621dca3b7c7310ebd19d60158349069e0d2c1a68ed31a1634bc68d83ad09dd148e29182cf1205148e3a1834f06960d342a586f310b100ae0b5802b126511ae1468dea843b1dbc306402b8cea24e43bc802b097624fc485914112b100ae2918713005608744ac85e31025087601589590056148c38985e3122100ae10e852d08d6244c4b688e7069a00ac11389209227035c348856488d708743bc893f09b6158c33a834b122611ac7a992ab0716216c2eb85d300f61a640b282e30815244e1a48f3a843b05a42918779069e24fc2978913043a46ec31e830b122e1d6a10ec7130439244e291871312b2178c409891186920d2c7c08f571c463d02409c5631025087610e894490270d241a58f531e76388c7b845238ef224fc48984bb1222257c27488e7123225943a084e902d2138c1a7834d128a253448a85230292406c4b6831b0a962fcc7d18813102a249c48d892d10360e443bb8920923305a41a7863d210a3b1448bc6a7128a249c0ff8914922724448a08779127d1ac636786b092232564485c8c1120d23f61c5885b0ae600441b948f786e20dbc0088fb290a30d241a7907b0d76214210ec95f043a2592479c57507cd1de647388f30ef123ae485895e90271d0c1a7834d0a96204c81b467591fa10c433a88f711d610ac50288f302d2261233ac8fd086223dc19989130cea406c48846758a9a19d2489c8f71182244c80d8169131d244e47b88fd086210ac80d8912921f3f941548fc891830c6c460436986d2438247ec90f0bc223f2489c2f311e628447d58a0491fb23f44b2490f91ee12ec27684e112be241c485c31b12062532483d01b12d9240e1a7834b0a961bcc8fd905e91fb23f427384ed097623dc4a2821d12bd23f6473877911fa23dc479893e91fb14bc2b248fb84762802460d061101a))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc0dc84df096212141d787348373111415f821f0e9612b424281b9075e42d438e8921108e0c8c610474b8a9e111425884dd101211ec21990b51b1e3cec7a9839b04a9091609f814501b63fe40a1840302c20c340af8561018602a428a82eb202a235a006c0db088a1a8406d800d02ca0cb418a824f048a20d47008bdb179e12ec86c4245888a12d42a384bb0aaa21f4412883515f61fa4574400d81b61114479800d097203fe29c8445061a01ec07280a70a2e1d2c04f804b18ce13741c285711cc100367fc8539088a038c070858b082203fc17382450aea0034350c4df0969003629c844505ce145c20886a10972003414c48f381b614e422287470a2e029c1f386352111036e06d88c18a32146c5a546e7818e1582322c5132552012a06dc0db0c8a0cfc43e882510e63ec4111865716062cb483d8b368caf0c6c917833b05de189460c46458c8a2302122c0e10dce162a06dc54f048a195c45b853f0e8e10dc479824f125604fc0a181611236004c063894310a6087c494893f116e17ac29f8747061a1b043669015235a0eac1f387db0bee145c25580db095e0f5492f492b82ca0cb4465465791e6093c45b85eb0a7e1d1c2a78437125604fc0a181611236004c063894310a6087c32b893f8ee618d40f783e702ea145c225901c8caf22dc29f8747061a1b043669015235a0eac1f385f70a2e12ac25783d90cae24fa495c54f116e10dc2f5853f02ca0cb433d86310bee247c49589431236026427287b89287031c023885292570c6c014892b070a24fe030921e925712dc1e984bb00c2418a48fc389034e177248dc12b005a030c42948f3843e30cc844891f0e56213674c812a848b2134122821f118321e44604245909a0914465484d80461912352c44b0d491916495891a8047235c802853f0e8e191401186e7889a35ba322c8d70a7e422432286350dce1a7c1f385e9002604ac429424583a20cb43a3853f11ae21340ba9015048a008c22686e711e6145a49ec87917d91d76061875c909b0c340e88327109a235c84486450dcd24e65bf84cb16c524766308b81162a24745b148c198c22f745e488c117b124d643c8afa91d331845b08b2511d22df2499cc09180e48ac5fe434b97a631845c085450695093657f8b63164e09345c0491b92362c4a498c87915e524b643e882510f248bc57e492b98c20c8a494c83517ad249643c8bf8924321e45e6491d81a2155a48dc2f52485230683d902d1ea9223e5518aa7154a29e441c8a8286a32ab41a88a88903f29ec1a88a74835b06b460f47f18a8e2a7c5418a8714d62a1426590d713151d6e3ad822f00551e2e2a789088eb70abc015901b1b520b04110891b16da2bd44bc8b668e570074008812a8ad30fe421b41a98a7e06a2160c16700570abc3f8891d058215a40158531085e1594834863d11e21d6c8dd830b05da292c59789250e56007c561878b0636230419a478b92422ef2395c92509761a9c2798479082a494c42d8e3916da0c6c19a881f0f162da459f8d8f111e1caa2b4c42f0a621594834863d11e21d6c8dd82d70e8e190c93b84ed0d821cc439686990ad224a492981fd1c7230440e48165077a0f842404929882e10541f090011bfa249e1de81c8805700ac8dd4921973e31bc60982cb18d1247648e8b6685970aa489e912d1fc20b2c803491d965e247480d8ac305e62482460c81d1fc22b7489e8b5885832cbc525891d11822db418d82c091832d343b2891d21622302492cb6905522c2a490cfab16d923065978a4b2036230460a8b9e923f07ec429491d82d21fc2452c69f18691fc65b2816d055e229447887f0914b247c4528b2f123a0c6c43e882523262b7248fc16d0fe222dc157491d900a2d32452d01b16d91d76063802c8017001400541a98eba0cbc1888747238e247446b90890d821b3445281a90b02021c85b8247247a214a48ec8d70c861b0448e475d8eba31c448ec1a92151245618d88418a3e3e8a3f8cb67122a2cbc80d8b6d0cd62b721a7c449069d0fd690985ae83d30bc428d80b70c4e24748a3850307ea210441287f103d12476178887310fa1fac41281e983d20b348c941e9816e189c0f4491b8a3e146c5cc4915843e245248cc6450c6a0eaa48bc2ef0ef10b065618c151699068e158818704763b1c16081a322d6074c08b802c922b2d945b38a4b165e227457a49138cbe415a488c6270d091a8e30d91b2889f145c351844e91f30fe48ed48c186362302432c7bf000d003e007886482e7003c0b948598a3a155c81687708ccb2e745c68b9e83eb07b40fa82ea855f2dac525888b11f2406c5b6831b055e2b748c9881d1fc21992157c85903ba05a4561852b0636252491787270ed2206c2cd8faf055d19968a7866490b321645b6831b02d23054561490b8c0e1cda42cc85915ea05a43388ac311422d9a42cc48d0ccb05a456142af8a9a41843b6907f0cc2199471b869b055d21363a58b3a8c5718ac157c2af10990ab627388588017002c1564639801618e2426c00b1099219600588649103002c440490780163eea007c00b001d240e0e985ae91f3222c0b58b2e91eb494c71c48eb9f3a44a2473c5631b25231e2b18f4091172d944458a4b16d6147459788c716ce202c57a822315ba1fcc3388b6c918f227457a8545252a087c56e48c186322fba0a0d1a90612) (q (ReplayFast.packedGroup 6 0x392223ec6750286058416e840f028a17fa130c261095a0b740af800d0cea0924186871309ca18d40ae850d08fa063c2a784331dde39246e88f5301ce363c02481c71e76218c7b8463584c212b432284e505ba057c0b08143028a003433a830d023a38fc201825f05d6098c85b8201075e1a4c39b4613a17620a447f8f2a890b0d2c49c848517bd098600686750286058416e840f04c2051410c85ff8296087c2fac5150b0f318446585858f3623a21f2c31b09550986186800d05ba19d40a1816102be103c1f2815d0a1a11f40a282190296087c13085158696407a242c0dd1ca109862a7848504c210cc92f8f6a89570c8492e4261861a0574285826109611216630833f10e23ebc2a3830d02ba142c2a7831b12621db4258825904c210cc7f58e491dfe3dac0d7820709922f8a130c30d02ba143c5dd8385090a1b542e58261201d12160c782bb04f111f60a18561080602a21f2cbbb0cea050c16e8145061a04742db8403015214541f2825f05d642dc71d873b01fe22f2207c853023a235c201826702e90b7606186e68433153c0068675088a14e47fc80a122de47c438180c30ac200b42cb802309ba012c10c8516849b147428d8b548433153c10c84331ef23b6c8718f7d00f61ff47248eff040e0a345754023888a0b74927400d8296003420780231b52407c824821f109a093c126443b964e0a8c58a440f80464124066853d0a9e11147fc8119101206e40cc84dd08fa23ca126c24d16290fc6285844d0b0d0ebe2a7843b0d4104fe415804707a903fe2fa85ff0755008e0068023081e0ebc09f8023088a14e47fc84dd0096145c07f815701860f9c2c285750dc637a207fc4450a9e14e409f84dd0096145c2198ff900460ebc006830d029637440ae811908f63cec2428145049e165c07f80a71ea610441f3806f0c26363c7bb839b07e2313a242c4bb0ab221f441282bf090a165c80f8bd316fe1fa458a448582be12b43a543af827e008c00684df081d04fe011800d081e12ac0068e011ff214e4222830d028a04fc0a1816102be158415f8403018612c4054851505d6091c80a857f090a21241d783b10e3a42d44238c388c6300b42cb834b049e16ce03d84b68b2f0cb4472456b889612d2255c00d00460954207c5451239095622290e91ff20c3470087b90962050c0b0815f0ac2100c49480c30152405484c4023881e008c20785eb0a9e0954255853f001a0c342488713116e1dbc272843711ae3b6c79d8f7d1e3a1cb41448f710ad622ec3f2879d1c5216cc77f8d8f00e6250c04c440f84aa14fc3a3830d088a145c46b847d081e0572255c53f0e8e0c340a2813f0286058425585971236004c1f38585048e46b22cbcff90806235c80a817484ab14fc006854f11da10dc2cb82551c0224e47b542558a7e23b484488d7027e09522cbd08911ae14fc476830d0e262c7c31885eb0f72095425b83890bb6174c48d89431b1e3bfc79d8f710052165a12ac6350e8e05140b090150fb5036e14c8516801b00348248da91242095406d894d0aee03342a7816505be0b8418a832d126a1a9449584bb09ee418c32986790c76113425c83b3070a0eb449f84148c774124066830d02560144100861b0c82249431d8b329257093c3dc82bf0aee4124066830d0256011c02890b5040224ac30d86411249036e12a800d209224842a78da9019a14f406d84e51292252c4a6c21f1099252e27284bb0a9e059418a832d126a418c4a284b892931444226882b2366104c3208438928b1cac71f8849117a15cc756822d087200a403040db84aa00344908da901b524f637482009267412439580cd061a03e417586e9013e0802426c72b1866213206dd0490e56033406d86e98c8e12d425b844b08331ba449442559242153c0068da9209203340a2813f02c2057c095882b008e095425d84190aee0afc27b90b512660f2c2ac871d10e6211c7d88c03185a41ec61b4933a092033415f857700a2105430d8641043e24948c189328833153c0068da9124205140b0815f209204fc095882b04aa12ec272869f209220ac06684150c82087c2a389350aaa21f44128657119509568248051008e1cac0668547083215dc15f90b51256087c49a893d252609541ea86090aae21f44128656927b09640e48b95045a105430d89249257465c4998f8704a63bc2492c9350636195c14b8823124a24f441f929c8d3f08b421c4419819a14f42a78419096238ec79291b30826190432386370872422c1d54419a0921cac29e84af048a24a420c88490afe15cc3744419a09242dc066853d070a24ac20c869f127f191c1d5492ba0921cac066830d0a2a0bac0e8825903de10545ca81c9054224ac46589358a3a146449e492b8a8e06bc49e833d0a3244da494cbcb0e6924862a7800d2092033429e84451ff204640dc880909ba11f423d88f38096145c1f184110a7a091406684b9071201ec0b282df0d4a0eac323822d217920260668ff9209204640dc8e008d43363c72480e71ba1091687386788373050c0af85610806200a06dc7b9096a20ac8d9400d801a146c28e8b55048a003428d851d16aa036c22286a111e6059406d800d0a360cb418a8e010976156443e8825165624d43f48b06801b036c7fc8539088a0c340068145027e050c0b0815f0ac2100c06180a902ba14541758247202a) (ReplayFast.packedGroup 6 0x12e2003c30d001a19d400380cd2092454c8d481b90b2e01ac01c816505c2200c2db80c1012a01d41c48387030e153c27b83e903ba0804320864720e204d430684391de23d040149008818319247578899040102560039049001a033401c854f0cea46a40dc816505c2200c2db806b061a020e0c3816505c2080432386370182020c04a90e28183069c1308bfa8073003400391a90a9e19d418681630072026e03d8185080645fa01cc54f001a19d400391a902c6036403580cd0372165c8a990490a7a0fa4124830d0296077424882190b6e103c201809b07c645fc0f58c670c82191c31b83ab0b7604d401c839502b100e601c90c9006203043cf87a5105a1f5c87d817f1dd902960e480a504bd07b60f681ea8433003433a8007235203340dc821904c3112c25c4219800e00348a991a9019a19d40dc806b00f200f42cb853d043212da09ac939126a04d2052c6111942339468e8d370076173c42a80a4843312e428883bf0c82191c31b867b17f617e42ee403da092033429e854f009613dc25985110d3e00f2035c00720920034066806b03ef19d48d481b902ca0b8440185b7061a165c0c88bbb030e080432086370cf62fec2fb891e80d700340038bbb0a9e19d40b1818500d507563688eae830b46a482480cd0a7a0c3403d85b708060f8c0f582010c82191c31b83ab070a056602580a9887200f2035c00d0cea001c8d48163177603340dc859720920c34054806b0806319c323863705760eac7e786450bee0bac85b87368153454c82480cd04c607c425b84b909ca46d2035c00d0cea001c8d48bbb019a06e4030c59700f201bc00d82bb045a072433d86010bee19e48bc403d882644bc20b4007843200f40358261001a19d400380c70b2e02a403080c3005a235c36484b70712246484440a980d6003433a80070186031c01682610b6501ae01e854f001a19d400380c3018e00b4130815704320c3427b838700d6059416f81f704e602540d8808280d7001c06c84bb0156432201ec00d000e09840ab80ab061a00f425d806b01b24322035c16505be07dc480403d801a098400386750186031c01685b3061a0034130800702ae059416f8187057609ca003c21f000d00e63e58558800f0864003803d10a60c340ae850b0a9e0984006814b092212d427b806b056a00e41d984b88073214c740854f1db603cc6e884bb0ab221c427b82490296077401c81871ddd00e601c8d251a460e5463081851e76169434487d50fae1ca43da811306be115c1f5834c80d7093c2fa4061849e018201ec2190a9e001c01e84f704c2003433a811d0b2e0564080830d0152058c135806b086e0f3c25d855910e6213c63082e505d207540e9840307ce01e428b843d053e161c1a58c4318963134359846880d712ec2ac88710fda153c06c84f7072a19d408e8597049207742488edb1ba2061c777803b052a0ebc7a9806b030a3cec2d286890f9e1f5c41687b507060d7c2e382ab8a8a415a0c2c377030a15cc2ba867f1ef10a5633d8f791a4a348c63083950076061479d85a50d121f5c3da835f06c20a541f58f770e223dec22a834c830b0e541bb83c5075a0f1c2c88f711ea6363c0c285bd10aa43ea135c16302b21d1c2f588d7081e099c36486db0b9609ac476843684d701bc03d85f907a502a62a78261001a19d408e8597000e0864186824f02ca0b8405485ff0b0e10dc1a589371886312c6268bdf04e21acc06e8e5a8153153c130816505c20864003803d09ee003433a811d0b2e0c3446b88990d92080431f8919086e19ec1c28346807b09840068675023a001c10c830d007a058c05482ab04d50f3e0f58936875f0474186807b070a100c8bf81eb0ae20802155c54f045a10da135cd271ed6465c49c858522b216cc2014135a32e24e4312883517d6132c5fa40a98b66103a01ec261001a19d408e8597000e0864127803d00c3161c242403d84c20594170800d0cea04742cb8219061a17ac46b88990d92080431f89190a9e10dc01e83af00aa242479d81c707463dc201ec3850bf20f3a003c261043200341868491238e00f413584e50556087c02080d90296153c2198e81000e3b6a02ac67b00c1010618690c300a9001e079854f0866092479d82bb1e3a01043d987bd000e04d413f828900d602a2155c4e502ca0b7c2a784331c9237440738d8f038641e2135c30d007a05742858261096902a663080a90696310419f83dd0f1e148a054c3e50ed500f610c854f001a09843898675023a02a425d84e500960e3413581630866156443b87ad1db63cec01e82e5080601ec03780791ea6363c77f839b1efa0a7c1468b18807b374479d803d1db60364124830d03ba07ac175825f22b23bbc85b8f1d0d123dec07687d5010a1e2426b82ab005206d4751426b815212ec00682610432471c1278675023a165c0a5851518c2232c49685588153098405485b3001a19d408e80a902c609842cb91c7061a100c0f58c6708fa1a4c39a826b0e7911f615d847d0e7101860308f7888fb0c3436a8267235a192a0f5c09f23ad02a6006811d04c205941708675032202a42e08219062a471c6308bbb029607ac23e8547067e21c47d784b70eda0e241c380750ca62fec1d785710c3111f6318901e815307ac054419185be0aec0c8426184320034130847c8bff161c1a58bdf01ba))) (q (q (ReplayFast.packedGroup 6 0x3475d824f00ce015652a85470aaa21f44128a5121b22a0441b8a88805b2ab435d8a7a805300b403d800d0052111429c80550096145c053829880ab057c01ec4dd1c0100a6003800d0052019c2a784f708663daa014c00700ce00f4014857714aa026c7c340298052087c15a4029805a01ec003800d00ce19d43ae803d02be058c698830d0b16100c8ac8029096a0ebc8ef403d800e019c0068ebb007a29542a3855510e221f47d78825043e018460f806a807b00b403d86750eba058c01683bb075a00f40c7811d00ad00f6003800d1d76019c33a802d07660ee4256838500f60c342cb840322fe00f40ae850f22b2295401480610ae22f4c34c865320c500f6003800d00ce19d401684ad0b2e0ebc01482b11f9d00b601e802d0a9e13dc22280771ff214e4222804b001a0c340ae811908f6162c28b80a7184e01bc02a407785ba12e2016c02d0079019e0338a48807b057c25b402d801a001c26e803d018e0b7401684bb153e29542a3855510fa209425c844d0b16018418d806b0cd2418a030c54715222a540d68a6c805b001c01e80c3018e003426e84bb02c6057c33a858b00c200b201ec30d007a01da04dcb97155a29ec3788aa2807b12ec003800d09ba2a7c01e8a550a8e155443e88250136088c0038a55001a2a7c32b8082813700f426e884c81072a645498a9714ee2a3c2a3887480f30a94423403d861a00f403bc15d0a16057c25c403d822e0474003800d09ba12ec186815f02c6162c25c851300c2100c8ac803c80c301e401c803d845a00a201cc23b053d00a654f802914aa1fc437a831f1552418a014ca55020e4984536400d9b52003482480cd0a7a001c186824f007200f401484451ff2046412281b90b2e059416f82e105c60c54401851708220e241c3806109be0952030c67f04b20afc04a921b00c23b8c7288f031e3e3e14103828514d5018690d854f091e30ec04d83ab0b5a1c745568923155d00a601e8039001a093c066800700c201dc01490490e5621242bf8573083100a60038077245a003401c803d14aa00a4824854f095a059418a832d128a418a03bc007019a00341278039007a018452a90490e56139449480291486403c39781af064629f2030ca550052153c2bb888f057e025418d806700ee018427b4077857e15dc7c38f1f172e211c543406789962942030c4bb07660eb41dc9063082a1c743208aa8807b00e4006824f2092033429e800722a646a408b81b90b2e059412c82e1062a200c2db8389070e00f45dd819106ea0eac31b91b3048900f691680290a9e295427b8e512272418c7818787040e29aa01cd049019a01dc0549049007a0034127803900ee3c9480e80610096033429e830d00ce03dc0b08e9b10560bac0e8805480ef003401c803d00c24124066853d09be1cac71f8067036e087c02ac22d00a9019e2a7807680c3412406684e50152412412784e51e4a4074066830d00ce03dc0dc816100c1019e824872b09ca033418680a509660d9c37491b2807b00e40069049019a07da01cc00d049e03341f480070296077401c82bf012a020c90d803d1bae3c7c7288f57013a02fc21d80670f3e1e9c93480de807b012c82480cd061a153c01e84f7091e006c008846f08f60d241708315013608b42a781f92179026e2a782010c3619042b48297230629f2041d049019a020c04d80a99ff204640dc905a8137020c0068007049e00e404a9049020203340148a55111e151c25b80f7037220ac02383d1085a487c1a8881f11c62aa2041c00d000e093c01c8095097613740148a550636418c89d887d104a19a403582230cad01ae534813714e100e62a7800d2092033418691a9022e06e40b282e11006020c2db40298a3a1464552400d9b520034014803900f6026c0af806a8137003401c904909be2532035c16320920954426806b03a20144499812a80d74124066830d109a074449e40398052003403d854f2092057c01c804b007a01aa01cc03900d738044a690488073412426e894c805300e4025904902be003418681630052014404d806b025603e47dc409b82be00e404d40a5a0b60fc4259409b8a9e438a04aca99152e2a54540883914ed01562a784391ea6363c79d839b00a900a601c854f2092057c00680cd0a7a00a40358077929212e2035c4df20b500a601c804b0a9e41240af800d005200f482d894c807b13dc23783e3082100e6824815f001a00e401e4061a35a03fc09f403d82be00f201cc01d002200e201ec00d209200f401c821f186500f6009821f01c900a60069049000e077401e822d00de01dc02c8011003a04ac014847b20b500a62a784391ea6363c79d839b005100f603b8011003a412401cc12b09ba416a006c54f02c600e46d4800c8073412408b91a9061a026a006d04902c60c340f69049022e153c8d4815f0b2e033429e830d001a00e4025803d0b6e319c1f18641015100f60af800d1776412408b91a900c100e627284b6801b412408b854f2352057c2cb816322a6033429e8007061a00342db840318ce0f8c8bf861b0c82191c31b83ab02b21b8433d85f90bba06940d8871d152a2ab45e98296801b057c0b1806f00f2454c01e83952092033418681dd092200348bf8201014a191c31b85f917f500368a9803d019a14f400640299dde363c4668f3a801b07bc25b83bf0a22) (ReplayFast.packedGroup 6 0xaac1458ad280c3290c2938b368053001c33880cd0a36031c03082f10a8a1fcc0148b2680c3031c06681350a3628ec5698ae7100a469c439887d0dea3f844128ae32372217c5598ad10c0e471c5728061035d031e09a80c7046a290c59c8545100a02dc866819310e62aec41d890521b5031e56a8167018d033628d8007049e19c406c826d019a15148a388770f5a1fcc8b28a54819b051409a832d0a362b9c40287430a8e0f7443887ed019a10f440a82c7248509b612780d9000e19c409a823514862ce456a8805016e431a063c545228e21cc41d8fe110e228ec5598ae710da47940638ad115ca1e0c56d40cd82ca12e406c80cc84c70514486405185e2450c166805084c32b8489a8ac684bf189c8b442358452001a0d1c3172325061628d883f1032425208ec4cf0aa103a62a390d70ecd014689a80bb2331001e028800715e102f64198886800f04d40288007148e2b642bd80b982ce2afa028c11d00a202e405e80b715fa146c0d140bd8172014408e8007017a29ca05cc051026a2b3a028c00702ce001c08e8051017203a48508b79046a2b2a074c0b9026a2b940b380e881eb2b8c2658ada81d32acc4508ae0817302e452980bd8b42059c51c40b9826a28ea028c11d00a204d40c2405181ea047405c800709aa02f402884bb026a059c2a780d504be3744219860501d242842bd8ba481d3146c5e3854501ba03a207ac11d000e135443c8051826a0984558805114cd02f600380b909aa04d42a7816701aa49a412f8dd71ba2139421940b9800e059c09a811d000e124405e80dd0172298c55685a114b502e652980b9147102f605e8545228e11c4438865304c502f605e80f484c71fb415542598cb62be212ac6230c4e2b920bfc6230c4e2eb208ec25504b2001c0bf850504c609b4130811c84c7001c0b3825504b204d42a780d504c6097c2198dd084e72bbc2678afa84c749a4003816704b2153c09a843304c509b65a484c916c5098e06a82631ba10966003817f04aa059c09a825909ca0d141e6426ba19a2b9a0bfc00702ce04d412a80070a36035412c826b04da151c2ab88731fc209840bf426d84be295457f8695213a14dc49c80dd219109ae6e8825f04c2098e13180b5016e2e0a131ca5f14ad098628d883484bf1e8c52e80bb14cd096606a851b0a9e19ec21b8f791ba209642a3855704c6196c53780b51711096612c826104bd098e586887084b309645fb42618cbe02dc5e1425f94ba299c11a8aaa84b32e2c4a38ba684ab135400340bd8642212a018c031017907be2a181ee83d709b40f541a98ce206a2123c4bd0f89091638c8566820f0bbc0834219826a1d6a104c3b11d250456193811483ef0bc410441ef8a32154a0f6c4e90ce506e617e8750836f0c5c59041b18a3a0bd40bd41ad8a361ab20d3c623052d069613d861b2241068e42c87710c52140c467419396562cdc42c8ad483230c645668b57228a2b9a0c2cacf00a22bf207aca55159a15ec5734007a03603d4003818515e22d5c39f887914c106160c2851b000e406c07a8aff0fe62b3a0c2c007203603d428d85450d5a155c43b87ad0309063e18c9192830b29541058ae682ff2b3c89a8ab4810f021c127865302fd03d65768b2b0a36406c0c240b98e8205241ee85450a3603042ab887110e620547f08fb12252478c4358eb1017203d408886a90f76110a0c2c835167105fe06c82aa82c70bc451d40518a8a2162026c19300a2013442941598ba612c201ac5cd0069055604b836707a503a607487c8829f231477f4143888a1f7a09fc44b0815011e2228047027e0262023c049008e121a09fc07100ea416a09bc7fd053504d61158006823b2bcc2648aee820f0bec17c8b9281ff0ea41d18d7a81f32d8c3ff8acc819b0de406640f784ee427c3bf40e5862e2baa06fc6b30ed103362a283dd0845031e28f81490a8a0b5405a83dd029e0b241f6877a818720744bf40c1a076132c41940bfa40e307490640a9888a137c87440a783a21f62016cb970059029631f82d281372d5c58a8155159902567b886831eed00b60168aa281073dec78e8eff1efa3a044428d8e80f70e847c040799b26039c6eb4007800e475203bd185148501ae0118f1c80ab457412d4023804601e458b4029862e1bfa011c07916460aa4580400d861a068a003d01b000e2954003800d004600a445b80410a36291a020c625149d00a60038a428047001c52a804100aa012c011830d0052111429c8ff909be43a428b835702323804258814302c2100c42482eb0afe091a014c00714a600a402a8007245a248a030c4bb124500a600380410a8e003475d855710e63ec401484450046137c04190e904460182020c00714aa0154006802323e20104003854f00d601dc219807a80ef01ac003807680f748b44918aa515422a741ad8f3280ef12ec4918a5280d7008c02a800d23e20104003854f15222a34547835b00d501be15988fa80d710cc79d4061895620c45364055800e29540038a430636294c01184e505ea015440e8fb111461a9c305873480ab0ce4150900e80532a4454b907b14ed008e0118029000e0034127921b1d760152011c06109ba00a4003800d1d76153c1278023012a01ac53f8ab1155e2a2c35a88b280d7294451f8a5310722902011c5390cea45bc38182dd00461d72030c029000e)) (q (ReplayFast.packedGroup 6 0x49940158007039a2922006c19303622954153800d14810156022926f00aa086418c8761113a08b45bc40558632153c02a888b0ec2150c18c81d515ca06e45b041d581421c0c0558b7d164a03741594055901601520e6c44522de1c0c906804b182d015618c805515ca07345b041b985e206e20e6c2f10a8a06e628c86fe80ab001c8d486750666153c222916f0e064834062813b0096158444b8c1707c21b2c36f83ab0712438a028c1cd03710116028804500aa2ba418a821903aa02e42a18af115d6451c4388faf206e0cc680d8afe862b2b3c80d82f101cb3eac57f4055808a014402a80e5147e0754523851b12f2069e80d8a5481cb2274028405580a2406c44e8a551476151c1788778808b0144199854f008a28f451f8a53063214743bb927d034e208c51d8a47107e08641239155149101160288681113a2bf4574879b15fe01545678219008a03943b0405586661e6c57f851d24fa4a5423383170a860a8457583310055014618a8051161e2be45bc831906660cac5a880070a3600ac2a1901b0dfe2dec17891a715c21c1405c8b2080a301541a28a3f238e47141959131147228ec523861b00a10d161a28ae906320ccc1a38007160e00ac28d8c150a861bfc55b82f1116e2b421a3cda911e22b444208ab6868b0ccc19cc54f238e05b202aca5315fa015443c8b80865714ec9004315a036202c3cd8afe861b0bd444488d485ff14ac93e428f8c360a3a17ecd8701ff03fc0fc42e99b123d3c1ce8d8285c7014c1b942e1802a1b92092c011024906460c883aa85bf186c0f2404d862214fc846804c85bb152c37984c12052410a16ac70516450a7e18082ff15650a2e18d88af20bd092e2a490ae84872ae43828ac280030a2c000420d95f61bcc57a420b96fa1bcc5b54191864e067415c8242824f1aec0ff409b860219b2000c001045a026a05bc1691599026e0008227016e026c56c8b2b15e2406c14f409ba036026c5768acf15fe0c6c0b491431569026e80d809b1672290c3d88ad481370b540b4812702d202ec80d81cd04960b7480d8531032242143d8820b013506463d88acd16fe064410682a90c363f5458a424b839a0c645298a3914aa14c4294820d228a1d0c30d824b1e460c2c51f42dda3e62e0216ac169024e18a410690a11471082e3d5820a85670a9c3a2429f8e7e2d5a145c231000102de05b8227000102de5a78af720362dd44068a4c80030a2c0b58001203602dc5998b7b06362b845a8816922862b1a093cab3091a28ea05bc233053e2cac56a8627148602dc0b4812715750aae1518ab8853f05a4858829f15b219ac5ab429f853e3eac33582f315650a7e57388131599000610f800115f22d4480d8b7b101a293a14bc2ef17a10006000816916562afc179901b1f562d5a136c3730026004414c41f99e6a3d8c1d28d88800309b480d8001061e14c4791861b0ebe077410f81fb03f2214c241829f05560a5a14fc563053d0a9632f865b15fd0a7e14f8296852b2aec01dcb2d02122c0a000c26d2036087c14a82a500020aac14a4001861e14c479181f903f6077487a8435072a0f0433d865f1bba3bd46ce8f8d0076444400042a5852a0a94155c67b0cbe3de2152c295061e14c479181f903f6186c0ee8563053f19ec21a83950cbe350c6a28f491f0a377477a868507d61a7488983ef1fea114c3e787d70a1220b414e80011b3a06cc1db8f0b1eba124c2e7429795da420c57f429595da2bfc18d8aed147a305455a426d851605ac13640bb817602dc05a8ab2817728e405d8a3a85170654526426da03609b213dc6b505521b4a13bc169158d01860308b2a84db09b413b816916e909de136827702d22dca13bc26d029609dc3fd8b3084ef47e4136816916dd09b61368b57159a2dec5c088a114a909b613b826d16aa2cdc565831b182a294a136d1f904da2caa13bcb5116662b1c18d8c15149d09b652188a11575095e2d1825684bf0df41bf800e808b035c02285d904760cac3a48fcc846b0c2c36e889083e3317c36e861504ea07c44214021804235b20f5c2b310a1074e36882b3121506be1838329056608ec839909f04ea06bc0f541b78b5e165a0bac23b056231d205cc23b065205d40e98307017106be4818476834708ec15891bf0b5e329a087c4eb021d02e615986d1213e16bc7e7403d8e860f7432d8ff120c2108424d82cf102100a63469088800f001c858802916ae068c09a8ad9148e02e459582f106360cec40e8fe121a22afc29f881b1f5e1d1c00381af0a322d2c22290b916a640bc58d824f028a145c07080e3007a0a6425c41af805202e4595813515b21fcc5ab41a3805202e4595879b16a9064e17a831b0a8e49fc41b856d103a3ebc7d88369248d033620886be818f147493e40b9805202e426a8b56817300a42a38135148e2b6486580b8810f2b6452390cb157d00a601480c7019a064c2a2914710e221f43f68825010e068c0f481b72325068e0d18a408327031c2a78029086e04d428d8545228e21cc41d819302ce2ccc12f8a42832715148a388731fc244d406a8a39016e3742066c0c70052146c06687f314aa07a45bd40cd818e00a409a8545228e21cc43b8fe11fea064c0b38b39019a2cca0c9d135159a0984066c65b1221031e01481350a36001c570833f10e23ebc3f680c721622b9a063c65b112a) (ReplayFast.packedGroup 6 0x340cd829102ce00c43c18033098a0acc5be879b16fd00ce0cd849105220c24124800d2426068c03c80310e06153c01982691ed6114421c8407069e3d048fa8589252e0f52019c19b09220a441848249001a059c90981a300f200c411f812108a20fa42a784f5072a0d94143805900f60f4c384803280f707140e0823904f20f8423640338612068c03c812108a2052c101824907a601fc3be85bb006501e60df81c31f8900ce1ca83d323ea03c46c7805b037a01e4453803280f339e42c48e6e806700cc08987b30e5219f4417819706ba3be202dcf1d00f6378c02d80791d1d01ee019814e80f339e473885ed1d11016612484510922153c27a839506ca0a1c09781210e061e0c006821f0a7a0c242a180fd07f645cc1e585590a2e11b4438887d087a11240f3903f104a1294251814700fa016403c833d01bd01e603c8d5f1b0209146cf407980f222340198f0d0be63c1a03cce8b1d1a39e4738859d012500c690991a907d212442a784f116be39447c480791dc607c413480630e123c0c3c384d90fc21efc01881571c263a12018c14b1bae170401880751b2501e66989213034614f418483e900f2055c03d83fb1ed501ee8ed848103cd01e672883090296080c0ae8dd7022e16dc89291f5033e364c7ab80790062071403d42918492003404ec54f044a05b203cce5100f20272143c6110b12343a134c54f072a4a2a07ec53d224a31ac0ae80fd1fad07c6248854f09e22d7c0f842398bf2180c1d541f19dc63d5c24f8f88817b02f456540f7861607c407b41638a7e12043b940f59fc2434482c8ae4818303d42ac88731f620304529816314920a7c821419b833609a207ac06701ea433411c419b84920894006409d9ca2375c7c48f03050e027403285cd0f52066a134c249001a153c0158007039e05b211cd2171591073e19686752352162c9098348830b1c0c090919e82c72df41648a50826b150c82785570a3a2df2063cb6116ba031c56d40df96662b5494a8b3681733f441d540b586b2405a02ac30b2375003602a8ae9001a073c02a8239203609a40038a3d15fe2be457880b515fa228414840b595ea150c51e91c72262141455a861b026a02d40c280df11be02e40b1426984720c0c1958afd147a2bfc57c851d0a8e059c55a914b0aae2b3c438887304323ebc0f581628473135451e8aff15f22bec2a38167156a147c8658557159e21c410c8faf0cb61dd20e7c055001a059c047c22f011d037e51e8ab5219e2b3a047ca3d156a4334567400d80aa0034576400b8a3e150c2ab88771fea196426287ad10e21fb441f80dd0cbe244c8f682690d0e1a1421387d3015a02bc002808f0016164c28383df0f2e224c440862d0d521bbc11c81ce80ab037c006805509aa2c0a02ac0df00aa28fa1a2c873048d0736894910701561a8a060c0c115ca073456540c1859202f4060831595b6452c5ae40bd956602f456342c996ee2b8c8a58ac8858f10dc163426184c22d42163c0d51ba2155c94380bb10e62afc56c8ca916a90b0e06c83488567131459a40dfa036037a0c3c4c5030d07563798b8e81bf075400680de84d303743e58c7e83a7057c08d40dfa03e0acc134854702ce0b0c0038abf1586146c0e98ac923b2037c86b41d385862afc28d8007064244c430d864f0ed62b1c0e982428587151c29d927524022b1c564864f1316186c46f8c5f107e423c56042b384d22aec59c91c70a8e1e0c8cb8b2d0a32435c60f426984d22ce443c8a4284d3407c0b38acb1472160c563822f0fea2aca08ec5450239096e0d7822ba06e2c5a0eac00d03aa295419086690a3e08520eac8790af62b9c1158b38839b0d4c86841b9897a2d8a0d8c59b0c5505d61fc889682c740dc575413595e612f457a40df898a2b0a022c65f18ed00360068ae9008a003451e4045801a011409a901b15f6037c10c926f11ae1b746d48be715fe1bcc8d340df95f6406c06f8ab5159e2bfc23187f315d614640ba8af281bf037c5674135801a011457d926f15fa0bd428e85450dfe1c3c18b8af301422baa06fc91515fd00360068a3f001a406c02ac8791629003602a800d008a0ccc0b181350056150c9378da9148e146c1ee84890e1621c416482c70496037c524416386660c6493781b1037200ac2a181630a32292462f87030c3602ac2be8a3a837309a40dc8519149106e618c854502c506c6033826908e9058e0b186bc830f1bcc89c405580aa086409a81dd001a01142a7926f045a36a421b80df09e22d7c2f585591e6621f441f8187104a3bbc4bf816f0b4a1a2416187cf04b622743318667120e2d745bb86ab0dde11040e7418f8a9e1e0c2788b5f1ed5037e62f81fb0e050156022800d24de0c641998055001a011493781b101be406c0c7851910f22d8a0c7c18f10f22b9a0c7c883031d037e1998c5f04d20284381861b01be00aa0d8c1b10372063c411883f067e146443c901b18d906e643c901b178906c618586dd18be1c0c8f7861b015615f444e8bc080ab001c015854300aa06c44608007066600ac262854324ca1af443882f11f5e417c80d8ae68363317c05087030c36037e055857d24ce2b4a02acae316a60bc428d86fe801b011402a926f01be04d4157854306322944529851d026a11d400640df94ca294452983190a3a0ccc2a7833b10fe037c41186a7107e)))) (q (q (q (ReplayFast.packedGroup 6 0x153c2ab88731fc23ec43e391e30ea60404353914d04ba10e478e40bfa03600345f98b630a3a1d3c124813502ba2dfc5b688d1017e20fc08e8b4880a3406c006800b01a62b3428e831902260cfa005c0d3203602ec5c08acd0a3e002c59c83191b522b9c7d18a548017406c0698acd00162b9c8668a548017077406980bb20362e0493a8b7b00a214145bf8acd12d22954005821880a3406c06980bb159a2e040068b630212014459c83190b19014629d901b1b524274573861b00a2295205dc0d30176003205ec0bd13c502ee08b901b159a2d5c52a85450175045e80d851f0a362e6a069c00d022e0bec0a5851d01a5045e80d8b81022e29540a5889d11e22dea08bd01b001a001c160854316ae146c08b88be8297052c80d901e82bb406c5c08b1521462dfa0adc00d15e221b455a413195a228fc0f48b0681d3146c58340c996b2051458e400f8e0e04c400740bd9fc20d1204ec51905de150c25e8247087e1bfc9208873059a0b3c16880e90fd6213c05e881103ca078c23283db0139031605580c9018a0b0c0754157848206da0a8c003147d053e15c8736810f021c3324147959a05063b18b62824f10fc093413b8a0e1082043c08717461be45c840a189220282083c10715a904d65c088ab16fd04ce3cd8b1281a32cb40688b3682432d443358ad8822f0bbc385410795ba2b9c3c28ae2816b21c47d780b5183e2ce45668117170102d643e882510e6041c5768ab515fe02d457e411b95ea2bb457f878515f5028657f8afb041a028208bc31902270be44398b8710f901e629580788223152c85540ff897603fa04fc09f03e9042e460800081fb093400040f785e60b2a07ac65b0eb100fe01f825681d3094c12881ee818f151c063406d82b601b2068c0d1048d031e18d817a817b1a9c12982df0ee502ee4308556816b1f1c63e40a1898a196c074409d8c3602ac05a40878e0a0752041c23b194d01e61808fe11f6220040a84061883a128a02cc55b0ced00c61fd84010d31000e00180590492003401880610432150c11182210a9e01e4150816d0a721c0c05581fb249609342ab887310fa20ec412833d16562ccc59b8623210d01e6001803100b21b5c0c2829080c309240068059044200c42a7915480b3027402c8061000e0abc2a1808700c201641268007055e150c2ab887d104a21c47d7800300621b5c0b387030142037c0be830524060a0407e87f300f9018600180310dae0924006854f052204848a891a908720aec03c8279033e06fc04140598062000c1858b1e806714dc2b74031806615140018249001a00c43388229044603d407e824d018e1fcc03040318492003410f80330062151402c91d501760c2412680df0aae03dc439887d05ea1e6c7d8882506761d5418b80fd1d8e042a05dc033000e1514018805923aa00ac0018249001a1d1c18586d122b21dcc0d4861b0126146425e80bd0c3d01662a784370a8a000c02c8167010f09342ab887310763f8404382610176095486d4059a38e035404380bb1ba100c6124800d0a8a089c124800d042207640eb81d10066001c001832d057608940158059049a155c439887d1f6200c441281a301be03dc17a875506760c5c085cb1b02fe2c8207bcb5516f2294c0f48ae480b30b6c17286d101ee210c13a4031849200340e882db05ca00c402c40fd81fa2b9a07bc2e50ee603dc0b240fd96ae21645c040f5849200341148338818f2b9456a879b15cd03067b58edb092e3d4a019c033013b0924113800c80f31adc45c85e480b7142c8364033a036092400680030066027411d832d06120504386858e8067000c15d8249001a087c0018249001a153c14881cf0066016c30584ef0e71016e0198737000500ce001832b049200341128291039e0b0406085430a7a0c2419686d50d8a016c30585f70e5a012c1d5858107c208f4133848102ba04ec0cf803280b7000c36a8249001a0a448d4832d00b6038407182110b6e09bc2dc405b8e7a484c36286d52352073c184832b0a9e13bc03c81a100b501e6184832d064a0eac3a6870d0b7209948c6405b8a9e13bc196805b00f2059202dc5bb072a0cb410181c9013e211413882eb042617741d683b300b6363a060c54f021606e425e831b018d02f6438887d1f5e209403d807d23261fcc18b8b2681272d74596908316c501f6569903715cd01ee1158b3880d3062c5f8406396ba19ac56d405980b228e482c8a5280b303d405e4031892212f48fe8ac1062a2922001c249001a089c001402f987e0b545bf400383361244124800d0406153c001821b042e00c421b8f791dfe17240af8edb00d20164228811b0b1600bc0918e8101e604443d9867d032d00c6124800d0006038c01882910e06074c09d403184920034001821101c603840cd8491065a153c2788b5f1a6200c48d485b88063000c0cd84910a9e13c45af8d3104920034108832d02da0c0c11082eb018214ec1c988f9031d000e018854f086e066c248803100f61e0c03e813510fa209405081210e06059c0a584510a8609240068e491d02000c3d987bd043e037c0be833d1db6018c079813305123df203ec03100f6066c2a78783049a150c124800d02da0884163407b8062066c24880598a9e13c45af878a8063406c124800d065a00c40b240339f1209a43c38bab184a4a5461440318492) (ReplayFast.packedGroup 6 0x1342036c00309a5019e0018b7480c7000c5b7405180062b12026c003168101060018a4c807b363c0e18f1c806701fc03883d2805f03842d7400180060002013d06111c2209489f4025880e4042011c2fd01fe48e40fc401780060652006c0030161002e33d8ca4800f3ebc830400380ce47540368007001a005c005800300460a8c012830d16f1008e3cd8b248017003400385470046005c10c800d0a8e002c80d80270a3a155c43882211f5e01ea013c00702ce2cda00bc007001a005c0138003800604ca013c017000e0034012879b16f100961778fab0019005e0068547000e005c011c16701bd005e0058221002e412410c800b064e001c0288ff90232162c90985af02c9005e003800d0a8e000c07e855710e63ec401e832316262c3c49d8b06800f001c4788041009a00340058007043e005c1888023004a00cc160402580060c6c012881b1f5e406c81b807d0cd62c82011c041009a00342a380030636002c003821f004a206c7d7907f002e0ccc3a3901b057e008c01790891e3a05d41604017800e23c400b4025a326009c19d40178016001c012801700830134005821f001a000c0208ad108c22c22020c04d0016087c006806306450096026800b043e00340018041009a003418d82ef0676208c41f80250ab212ec04985330581024e026800b043e003418d82ef0676208c41f85590666406c2488ecb0cd6041a012d01b009a0ccc844861b001a151c2ab85190125001e006804d000e0b0404e80250006002c05082232172042c3f9832315a102860058b530a361fcc1118ae2813b0c6c001878501d2061a012c00d009a000c012809d0646146c090409d82622c3a026c04d00db089c005404d801601b4005803d043e0c440068003013a0cb4026816716062c5c56a831f05ee02841608033165a146432d82148143000c5818b17046e0c7c3a38743203601ec38288d911be1dac41f85010a320fcc2ac8781165a2ca425d81cb0d9e0d9405d404d813a002c01e821f001a000c0b3804d0a8e2c0c58b8ad5166a008c15f82f7211233dc7748f1d102e10240ef8dba813b019c005803d013a02d428c80a104c60b0205acb2d002f047c15c801707ea42b2050c09d06220034050847f0c3649ea050c491165a10fc04e800d0a8e155c4388faf10e6002c3a3874324f6418430d82cf102224341ed8162813b00342a390890c360274160824f01b2196c93d868509fa419444f409d801a0acc32d897a807b002c01e806d844a2cca01ec007058200342a381671656146c01e8804804b087c005400d8016406c052901b001a2e040368219004a2b9a036d01b001a2e040058543252a023a006c0a111e2406c005800d0142087c573814b00062c5417b832d013a0b0405a8b2710be20843d680c510a6040403686a711ad02d604e82c12036052c00580a100062c54127814501c6038405a80cd16c642b428c82a102f102d680d8b7f0552490449c924d0822483204ed01b0016028410f8ae70296000c58a82f706221d1c1968543247e02745bf8b630d9e02d4593843b062e217c11b924102ee206c25d84c309fe14045a4880f06ca072c05dc447250902d6050831120362dec005821f15ce052c0018b15247e2dfc04e8b6308fe186c367811f016a0fcc0878b48816b002c43b8ff50d0a194c00b820e8143406c45f901b00160284052c22716f5028680d8b57001a002c0f4808f843e2b9a033c225001500f643888731f5e1fb401e40638a32018a028c00301a22c0a020cb0f0cd62b42013c2ef15a100360058225001a294c28e901b14aa290c18d800b004e28ec93e8227149d009e521901b14aa0034529851d0016088c020400da0362954521800d0432292c51d800711e20142006c00d1486009c85c8a4880a319ac5274027a03629540a8831b05de0422006c00d203629545288a530a3a064c0b38a42801b05440b38051034e003410c8a4b1486294451d80070cd6293c2a0921b004d01460d38a431492294403382ef05521464063400d834e034c521400b8016023c006816720362bfc2a38051043202fa006c00d0016406c0478aff00a2086405d400d8016023c0068af920362bfc576831b15ea001c10c8acf23261fcc3cd88230a322bf441f8af3217215041398558801b00340058aed05de406c072408f8016029405a808f016a02942a1800b001a406c2a7867b15fe2ad405e8a3d15f2096428f82f9017e056c1aa80a10aae2bac6d482b710e62bf47f08fb10f8e1d4c9318f1b0d4e04048a68438816b059c052c4910016003480d81350226047408b8ab5147a046c28f833f0176029405a41358922002c006901b02262bfc576811b21721e6c57e41138016044c579411d8016003408b8af920322bb208bc00b0661044e006800b15da0bbc80d8aff0636042628c85470ff102fe56790cb156902f6005800d156a02f457940bb959e2ad448a8aec80a328f4005c00b10f20144005832124e220c2028c00b10f2014428e8835001501460b3800b00a202fc05d86412112294a069c78514a102ee00588b7017502fe51d873f148502ee54b81ad154101460058547001a290c48b8a4e8017406c0698acd14aa002c10c826a8017406c0698acd14aa150c00590cb15cd002e80d8051167208bc2a1901b001602ec0698acd00a202fc3898b39001a2fcc5b182fb0a3a)) (q (ReplayFast.packedGroup 6 0xcf440d881d207e3f8402680b3011d01360138b3900ce05a456682f3000244a479e814d170213e427d8525020200845b18b7f009a2db408b8153094500f6033807d065a05940138b39000214bc2b2806125560cf4724803d1ea620840a5841f20b9018600080670a5e159425d807d065a05940978027167205a4566814909ce13845b18b6d0a4a10fc2a4833d1c92349440d903f00c2092a03ec02716721a040338169159a0bcc57f8319066a206c41087ed0f5a002c57f8a550d02019c000842b0ac60a9433d80dd023a39340a180ec80172bfc5bd800b14a901660138b3905420aa41538b1501062c9a02bc02716720004014805516fe0aa458a404f82423dc2013c16b00cd008600080bb1b5205ac321901b034200842748563004e22c41ba804f0d41009e0cf80210ac6000405d832d02ca4aac271901b02d236a429d8029004e23d408981090572067407f85f700b1009e0b5802109c600ac0cf8563000202ec1968165255613a425d800d1b52406c0c381a102d21c4c3d084150a220f840138109010a070c0d981bf0eae3bbc13f814f0d4e015c06280b300fa36dc6dc87931b8d03163358aba80fb0bdc059807d04a236e202bc1471629009e32185f703e60d0c1d54021833e0cb40b28001017605a429d800d0e8e15940108d611fd602d4257873d0252145c88f81bd03860f8c1fd8057069100860cf832d02ca05a40008643001a008401382d3163e1b3c05a8119091618cc16c80c505c1009e01080010a7615940068da902d6067c80d818701760684196816502d21d1c01380ab08120fec76283930a2e120435382ed087a05140c786f70cd603e458a418f82522c0c55d8b2d052a07fc03e8007028639d20c3cad115aa40645734027804e0694059866b1599009e0c38dcd004e071c6e181311ba5009e6e681a70286063a010c0010a7615940cf8da902d6190c80d81a1065a059405d8169001a1d1c6f28405080e0fdc76282d309021a9c1ba81450092068c0d3802700423732013c1a501662adc56682ab004d069e4738dd701ce3942010c1430041069655d80b31485068e5688ad515662b6c3ff8ad28343290c52a866b1475067e0008da902d600a4119419b852647fa0cacd81026236120c9cd9702ba36020c7cd511aa604c46aa418b9b26365c09f8d84830f061c6e081331b91061e09f815d1b79061605183fb07cd05fe0b785c901de183c3ee87e50c723e7a0becfbf01dd05ee216800082f3136414688ac82ef00441ba4175886213842f0417382423d8a0b6c04906e2059e296887a800f0e940034163874e001a0aec3a3000d0226044800682b713340034153898e001a0a8c4bf000d052e1d0800682870e7c003413f873a001a09ac39b000d04ce1cc800682630e5c00341258752001a090c5e3000d013626d804c804f0c6c01340458cd2011205ad0b9016902c618d80b0823314dc08c40ef80ca03ba05fc3b5017d024e2d58092801b4214006409b8a56026a08fc01d0249047621485030849046e015909d055d046636391668047008c1ec8006822f0dec00341138d860054067410b827e116a069c3d701a6001a03fc07f1d7d04261e98613000d039629a852b06023f847d8809b02a6441c288828e809b111436c911f0285001e0038b2902d60132003d01b169229140038ad7009a039418d9193103a3f848a78108800f001c072c0e5168d001e0268109045a044c58c8117168a042c003831b020e2c3a08bc2f5054e40c2089c22d0216001c587810f85621f02085c0e5168e013408592830211042e0268007063605a455e827b1686000407d8b4481cb01340b48001000e013407290691685039602680e5021e10bc36c810a821f001c5a140e5957a001c18d804d01ca10bc08740e5957a001c18d80e50c7a043a072cabd009a0394089802909e64502089c0070636043a072cabd000e0c6c0728227021f2a6c5db894118a5039602680e5168a1d9408780550fce4354802867f0ca204a47e38699038a39ca087c00717c21cfc5db40078636043c003411186da1582003cabd0a42001c40d410f82d20132085c029168a000459f80550f0a2c1205cc10b1f1e02e47cb410b82161c543908f8882173e4438b8f8081731c6c7c340518a161592014c10b211200a4000927500a21a64217816c80a317c42fd80290fce46ec36082db017100a602886910a621594014868b0e5a3b12014c0290fce0002014c4e909da1a4484286cd0d821cc4298868d20d200a46f28dfd1bf60dbc02784170c2e249a014c5310d1a3c8c01490690002156c20a83bd03fa494c71c81c8821718f4000410982d22af2083c52b05e60cec3b4881d0d4e3f84641838080a3000408388f100a1041e00092750f2103fe1948fdd053503f629d800081df172473440e99b361a0c6ce4095812a3de2038c45f00e1039627185e081bf0c1c3b487270d4e0692069c2e91e9e0ea41cf8f5081a30eec70740cd966e2c0c35d8b2c818f0b5c8de409f8b86027a05ad08509c614c422280b4816302c482f40c5857206aa05fcfc1050202f603f8ea101ad02ee276842b0bc102d635881ec8163226c08840a1802e0102006c00d008101f607787ab029901663c68058800701f403387f5000502760b9880e81270f24024837480e30e8c413901300e1000e0018ade80fb000c57b40718006) (ReplayFast.packedGroup 6 0x6540a180071e61027e21c809d8ac6239c463809b826a3d5a047c5cd02f1020e06b90b11c79015e1718473003715cc02b801b109101f67878d7502c63c62037ceb31ac237fa033c7950115018e6cd8f5b026a3d1a030c0611e7e04947a1406182c6001c7bf4059856209e202bc57506d60f9a026c2f305e22aca01ecf6b1e76001c6c7402f834a2b5200cc18b0032050c0a58f8080533cec6c781351ea5005e0b58016804f0084000802f16f236a40178b79149e00a4590802716660c6c0318ae12326118c40d881d16ee05a47d78fe1158e40dc89e8b67016a2d72017ca4f004e2ccc0148b2112aa018c00083e902d22b1c01e854d0636206c40e8faf1fc23ec483f876d0dfa1714330802e807b009c9178b328053018c13b802916ee009c599831b05e600f45b38fa9210100f6527803d00522ddc2a6802716660c6c4aa806300020fa40a2804d103620747d78fb120fe1db460f85c50dda198457c87ef005e2d745bc89e3227a1d1c5878e9f15c101360138521166500f60148b77004e2ccc3e18fe11f5e20748408c1f0e462d9c57c82a1028a42b2014c02716660c6c031802900de02a40b48b0f16ba0a5c56340298a9a009c599831b00c6255400083e916ce00a45bc8a4f245e429c40d881d0e021bec7d78fe11f621db43308277005f3ac4883914f036100a65b3832900c600040b480bb158e00a4031906b05b20ae439b81b5188900a60068b0f0d4e1b3c5ae81510ec5009e0b58062802f010411880168043406c00540199b0a3d4c7ac8563024a3d5a005c021000a002c06c8a5500ce000400c8b8102d236a456682b915ce22a42928b6309d21b3c39c401980ce02dc0138b3914aa00645bd8029162a008400580d90002019c2978bf322962d8c57384e9005e206c40e88210fda3f847d887c701ca026c7fa842b089207348ba836d0b160182017c027011e2ce200cc029162a008403380010032450407d816916da12ec5b18127159900a60138b3900ce00140b48acd05e600840068b8100522b9c1c8830715fe07ac0614029804200345c0806702d22b34295800b01b222a452a4021800a002c52a80271672019c5bf8021170200a4573803d162a05a41588acd0a56318c7d2864d0d4e1acc57f805916c609f4017403d96fe009c0108b8100ce2ce448780b680532dfc01380211702001459c806702d22b34487810f16290086005802115fe0384002800100522b9c05381d10c920c3c0ab80cb03120802014c00b00422bfc070802716722954002806702d22b3406c80b311521d1429282a900b22d8c58a85af024608d2010c02716722954010806702d22b34179800b01b225fc41087ad1fea03ac0598ae720d201f45bd4021804e2ce40108a5500ce00040b48acd001603646d48ae702be08cc05980590e8900860338169159a000402a817522821f9c00f8b1516da12ec3538140800b00840528067016e29540058021004e2ce407180e104062c9c18b80d912d20524179802917021d0417f852b11d60cec5738727015602bc056881b103a208430e8fe10f5a478c0768101000a00f458a82370206027201ec32d013e037a014c02716720bcc593831700520cd421d82a7001a2dfa014ca550016036400088210f5a03ac0598da915cd0086593800b01b229540138b3915fe00840148b7b007a2b340268ae700ae206c41087ed0f5a3fd403080ec80fb04847cc406195fe002c06c82a51f32052c08e4057804e2ce400087771b522e02026c149016622a407584ff0f5e07da01ec16900cd00a603380b700522e043a08aff164e002c06c8a55004e2ce40a4822d15ce453c7d081f68053019c000842f00162954013906900520154478805715ce0ad415f8acd016637846dc4021804e2ce452a831700ce0004010806116fe0a9c01e906900aa23c4573801f162a2b3407b8b62807b019c000842b004e2ce45c082f5066e20747d8804d0a5602da010cb7b00ce000421582a50cf63de2005c07d16f600f45c08067000200842158a5502d22b348a58ae7043e002a01ec06700020084215807d007a009c59c80bb16fe0a9c1548b27162a0454005402180ce05a4566807d16f600f452a80271672020c58a82a916fe00845c0914b0f8e2b9c40e808f843e1ddc57f408380ce020c047824f16da059403e8b7b007a0a8411d909b022e03145c0802116fe054c7a985631ead0316047806702d22b3452a807d16f6452c0878ae6811f019c0b48acd004e2ce452a807d16f600f4593843b062e0a9c5bf800d1702452c0838ae6810701f45bd832d15fe2954152867b01ba396203ec03d14aa019c0138b3900ae2e043a08169159a052403e816506520cb45938aff045a2b9c8a78fa101ba07da03ec0670002020c00c807d025e35840008067010610bc0b48acd007a015c5c09141097603ec5b1801916da10fc03e8a550a92045c2518e3510ae03747f08aff229e088c573408380fa00f40338001085e0a840138b3916fe0a9c1548b27162a0ca4127823b02ca2db484d81171ea501f601e80571702019c000842f14aa08b4573806102d22b34295914f1ff60132030c4ed228101360138b3917020bd4033800116fe44cc1568b62807b00f45bd8a55009a03741138afe809b019c000803d16f610bc724403d80ce05a45668a55004e2ce4000807d065a0594097803d0856))) (q (q (ReplayFast.packedGroup 6 0x89c34c901b0cfd006e00a80eb003622c42d8809d0042009c3b28ffd0129006e00a809d01ba03640334015813a406c303801500360cb40b2821b004202de0968026803719ec7bc82a5004d0056303815f01c203640759229002a406c2d580b7013a008401385f7003619ec096401b81d6083c0c8801b21cd03c601087051481037607080eb01b2056206dc0ed0046030c0768082813f037c05f403f9e7600fc7b8406f9aca3b5c0b18ec080cf3dc47a9814b1b1d01865978115166900fe0998f52802702740098d9b1eb6050c7c1401b81b62ea2009c0131b363ddc003809d1f05004e0008013007e006c7a3806100ce02747b640678ffa3c140548f7f1eda0fdc7c980671ac2046c24c8ee480cf17342488517095e3b9414684d90fc21efc4338e310cba3a1c7178f8a80c33d1c0008013007e49b445e80112452015e44b83f7020d014e070856b07c218041d5403f9a6634142d5818c8037004c6bf8d950b56174c00d911d06e5006e05485ab191649b445e801106ea03b444b83f7017d004e00d8d7f1916015c6c88d8b007e36647178d5d002602a41fb87fd1f2635c402984910a2e12bc2358d66802716d414183730026004414c8292807f3e4c02b8d911b16322c34d803f01520fdc3fe8d7100a6124428b84af00ba359a029c11b1ac212646b3403f80ae36443908c8b0f6e35ac47b8451007e014c6ae405d8e2a053202bc09d1b15006e00d806080a7015c1c6401b824a01747b2801b01023c046b088fd0c5e3b7c7c984071c9613640338dd48037049402e8f651a52014c06e84450a2e0fdc00d826c80a723dc3fe8f01004a37542488d2901520fdc28b84af1f263b7c14684d90fc21f8c3df829d1c62022c7418e4b00a6027c375405d813a01bc24880ed095a40047c98ed91dde1fdc3fe805d0b323bf414684d90fba1f845ea87bf030638c409c82491cfe03c40cc406f813a020477e815901d611e47ba862f25563acc7228ed91f263dcc103828d0e2a2bec0378b2282b3216c1c5857302ed01862ef8061013a3cda0abcf6b1b1e050c7a9414f912e18ba0a6c69b011d036e06d8ffe810b17440164083810602147c081631e81036e06b90b11c85023604688fd0096111406e851700360dcc171801101b50236086836f011a0dc42b9911d01a5011e06e8046822b1bcc00540919f12071c048406580ca230a067c50d017d028e06780d501460452038cf211ce601c4788414782ba3d62098c13302623e02091c13f1e89036e06e81230026036a0a0c0a91fd104d60ac802c8007408400141279d8a000a091c167000504760b6800282331e8400141159d72000a087c2c5000501460288002816b02d400140bb8176000a00fc01f0005041e36c800282071ae400141018bc2000a07fd00d000503ee8a0800281f3319400140f7857a000a077c7fb000503b626d800281d713a400140e389ce000a070c4e30005037e270800281bb14b400140d989da000a065c169000503162178002818710ac00140bf8aca000a05bc55f000502a629780028113022400140a78de6018a050cf391b1a058c7b7409f8ae60dd204ec5630005006600c80028137030c001402d805a1832048cf6102863682007c54904be128c00784a08113020c04288c702c63e02042c125000e3d12041c1931b25010676a84991ec100e6020832f0072035a020c02d0439000e80d80a1044e020c0018040810708b405040638a960c6c7d4907e808b2b0400b8acb15760a2c5644043814a3d0404d8d928073174471e860c806f081432d8ff6805b00b42d58603006e06ec3fe8028806f00b40e285fd0c0618042d68eef0b5616a42c88f3b1dfe460c02181830f9e020c2d48f7b0b4e3ddc2d68eef02de16444038f790b92183c483869b1ef900b60e381b50c061a5c2d58085008a071430086030d2e169c2d48ec50b5a16ac9368feb07fe00dc053805f005a491401c8063000e11746bb87251545018e77c8f110e4a0a14543405f9b3e001c7a540378b52071430186970b563fac02285ad0ac63d046c98f1f1f0e3bc477180371fce1f4487840458b5617f4301804500be10e403187fd010b029404e40639ae63be4003806280bf17f43018439008a16ac2b981bb1d4e017c031c5631e05017e77c81311df501162b9860301521bac30085fd013e201c21c85a70b523b140b8843507d207142d685ab0b22017c04281c700c635dc6ce8d811ada361430780431fce1f3c3eb867d063a1ed40229022810b071c6cf405f810a0224031805f1e9604d47af405f80be164405b8f111dd63f9c3e7867d01223d3205bc05f02e204d47ae8f151dda17243078fe70f9e1f5c33e89070f6a065c022c3630d5e0112054c6010c0617f404f88070872169c2d481c50b5a16ac2c881c7009602a405b8d591c4e381472d805f04a6230c72e40b78b5a16ac2d480b70112039c05f85ad0b5603147888eeb1e9205f47f340c580ca16b42ba8007026a030c0628fe704a61f3c461867d01de3e52062ceed1b6a3bc493681850ab9030e2b18f1e816f35dc6ce8d9f1b0235b4077804308b102a605480b71b3a367c6cd8d811ada010c0bf40b7811202dc05fcf4b0ac6001c7c340b78ac602dc39280071e2102de7788f8502fe3e0a054ce271cb61c6472e409f817e027a053cec9000e35a204fc5fd0c06071c2d5809f014b) (ReplayFast.packedGroup 6 0x2348bb8049045a035407d8e0b1a4e2ea42064035811a3742009c013002100a6014800080130024008801f045a08c41138001005200d480d800b00a6018410591d3041900d6029901b001600ac06580451762018c56a8a430fea2bb2014c011003e182480d80530fce0154802805080370b9c22740098022037c0044011814200fc00880350201004600880eb011a49b47a94011819608b4046801b11ea041c0088067246600a200dc01b014200fe9558004803700fc113823100a6023403481c70d1e07140839229056a093c03b801a80d300fc01ac03500d10146029863d0fce015402490d50cfd00fe0468001082a1a4c01f401180220014256805080d302340334065818617ba012c4450049018600b80608037023400d405f8ba6024202ec0c302a9016e00a873c80a7005404a80230c0e1cf2028c01509e501260468698804b05040884023802a07140118025008701f401ac41b0009009601181c5002a0062011c0231ac20012011c025006a008c10480751c7204640004035804a005406740258386071400a808d006a10d2011c1c5002a00940118035815202fc0258005011212bc8a44023886a008a012c015011a004200ec08901b2001200dcf1301a23c6a009c09f00010026002810f0001001601a801b004a00740098053000a3c847a2809d00fa3e0403a81bf1c7e3bcc74480f304a2393c00487d71f69001600d8025003a004c04e807d00ea38fc0098025003a006c03e866f006a023470787fd0e7a12440388027024200940468027006a014c14d80d7000a2c8c32d82851e1500d60e18012804b007400d803f000202a4009801d00ea026471c84151c1e3a9c75080bf020e15fc2b980d7002a002c05b82310c7a070c370813700d201aa00ec0130386004c024809900e608240128053003a00d42488107012637ec02180531d023c748828efe808739f478a8efb1ebe22d47ac4035803a004c01a802500a63bbc02180151bfa13cc2288e8106823dea021c01d00260094028811d007b02a405f401d8026012404c801d004a00f400980490132082401280f101820054434403d820e032c3cc4035837e004a012c001002e004c0248f0921ea101c04c801d011a06fc2cb8233018e059200dc1c70027001c04e80070026177c033801b1b1e014c0b18f3b1efa009488d8f7a804b009400a84f309221ff402e8efe804b041c1c5401b8026177c03380070096014c2dd85d70bb6035c6c781631e763de477f8f7d004a05c47bd84d90016165434d87150fba006c32a8880804b15cc2bf801508f2435437084f306de03f400183fd0951004e6c780070096014c7b880131c0e3a0400081231ea63df401285d51bda3bfa012c123002a21bc07581070216016c25c401380a600a43fe926d1dfe124408f8f7c800f001c008c157007a00447b58f71024a363a008d26d020e02fc054810c800f012c0298007010600446c98f8102963d5c7c480c507ee101420387fd0026375c78184d90fba1f8c5ea829d0302022c7788e51029e03fa008c0070106014c02f8499008212dc70080ff107a009400980431bf600443fe8ea1006a365c6b980e90b261c6c00d4035824a3bcc6ec8f070b3e078401a404380be126405c804280bf36840928f9080871ff402181251e0e05347c740439b2e367c0708d72800f001c1bc8043096e010408a8f888087001c1bc8053092e12dc020c0170055001e00384b7002e01040154007800e00445ca4007800e3d5c9368053011a034c3898fc11ca21244021872f1e3e3e2425a8e01089a1ff478180650b9a09246f7812b1d09010e2488f891f0e023406987130d361ff40478f02800f03e4098800701ba12440218fc11ab20234069805300be1cbc25a8e01089a4a6c6d08d770e2601942e682491bde04ac6af405f800e0374046804301a61244389805300be1174036885d0cfa1ff46b984d91b4103e691485ab01f23aa4202813320b6010408d41339d5248a41fb804b112e49b2098c04300a61ff49368ef909223d3408fc4d9051a21943f04053999e3b6c0468001018604c4773811f1daa174c5ca80d3071e49b400880151ad2014c44b8ee3000e48a4764411f9db6000406181331ad2050c08f41338262071c77341319db6047c76d80010186057409f81251d923b541048d68824722f49368011020e48a208fc09d1dc5045624f84951dc5040601f809d00f903c616082af023e1e0c8be40eb8002045c075405ba466016a075c02b24ea0aba04fc0c30152027a070c49900b901060208f5681a7174c016407180e23c7a062c435011b0314000404781da011a011c023011a034a06ed26d0085036e09a80da81b33fac02140d1883e387a03bc6a100ed028607d8000812b00540bd80bf0152000203ec07d1eae051c798407d826201f2040c1531ed101f60918f4080df0054080401b8b7e179c46484d8802b027400a873301b20384075806f00363dc46c7816302b23cea037c09d002a1ccc06c81c300cd005604e80e101b201bc9368015038e00a2037c01501b2025408492ab019603640708015012a042404081c9000203ac2bc806f002e00ac010854b0e8601f442d925301420a6c08c8289093a03c41218b1d15a60f6c0a488ee812b038406880d9002a00fa00dc0e101a1005604e80dd01b203ac00a801b00ce22c42b985750b62)) (q (ReplayFast.packedGroup 5 0x3c00b800d005200542ef800900a2035c02a80270016008c02081030062056c5dc80c88063003400a805101ae00a400580270cb63d9a011c00d001e005402880d7005202040054015801e005c014901b004e002c090801502b6008c017c0371659008e0078029004e00540a980410002012c02b8022805300a40068051004e406c096800a8053009c25d8018804700340768032803f00440054019801e048401a8f80802b05cc0074013801a043c00c4011801e003402d8039009d003e00b804d166a0036026800d0002027c00080170026051402985df0042009c58b831f01e9003602680ef001a005c0158015001e01bc00080c3022e00c40148f56801f00340138017009a2cdc00b802b009200040108ad50cb6003c581801111b2307c10f8aec8023007c011801501ca1f1c014802e801f008400f8549002e1b5c0d78061162e236c46e8705204e40cc008400d8002013407780170056005402680cb001e2cb459b800d017600ec09481511d09003e01380170056013402e912923c6010c022803b0a5601243a081490a9224bc56a8b2d060e10fc082806111b2236c7d881eb102201e481391071d622c5c1ef86210d5e003a030c0210eca307c03d839115d9017601380490e9e005c015804d0f861f347d788d31d621a9c0108ad504b60332026c0cb000200840138fab05ea0bcc0268da91595016e04e80c3003300e400c40598786106a02ac0c1096e00aa029c02300b5002600480d280a300240424039801200e2016c0090059006e85a801a8093452c00d4045815a006a021c0af003500fe00d8d971caa039c6ec402f81363c5424a8f28804f00240134019805e006201ac09d1ee100ce0048445008e036a00dd01b003500be05e802e8033010c00c403185a61b3c05a8405091600a40178e9b014900be08780048037006c0658a3900120bcc5278fab00150046002812f002100a6011926d00b5007e07180648037005c5214013813e0012008c1170276129a004c227019600240978011003e406c02980290462004c157801b0062002c1168bb1005e00cc5248a5105ba294a019d01b0016014c05980a715c500c6055803300620002019c009025e004400f901b00a6292452d8a5d01622962018c0fb0012057c008901b00a602343508097078e03dc1f185af010e3df200dc035003608b406a401b811a00240088609006a00fc0198013003603ec05480090022007c304808d00fe1df4018857f1752349c28b401b801208c40098011045a044c09e80a9007e007c70a816100521824046805d0212028c2f481db1a4e006c24082eb062606fc02c403f8012004400f86092036) (ReplayFast.packedGroup 3 0x2002404e80030026002a001c00f002e002406180030056054c3798f888007003400880050012030c02580a9003a001c20283f7004a049c00188a48023009c008800901860062008c017001e0024061815302b600ac023802701962b0459682f31f56007a002c00f001a005c00480c3013a009c00880050242002c00a80590036054c0ad802b006600ba00dc009018600540138019838e006200ac00d001e0024061800502be009c090809d0096007420383f7007e00b40e2857f00be006c0cd871f0e323e1a004c00f002e3df4004803d01be00ac37980208013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28547 : (runProg 6 (evenMask 217) (s28547,get4 s28547 0) p28547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h79 h80 h84 h88 h103 h111 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1146,Z4604,Z1146,Z1146⟩,⟨Z1960,Z5592,Z1960,Z1960⟩,⟨(R u84 Z2669 84),(R Z7087 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R Z4838 u72 72),Z1362,Z1362⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨Z2840,(R (R (R Z7271 u40 40) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4026 u72 72),Z459,Z459⟩,⟨(R u29 Z1510 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),Z6541,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3016,Z7613,Z3016,Z3016⟩⟩,⟨⟨(R Z906 u20 20),Z4170,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 Z1784 39),(R (R Z5056 u12 12) u76 76),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2513 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R Z7822 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1229 88),Z4668,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5660,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2745,Z7121,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R Z4874 u72 72),Z1413,Z1413⟩,⟨Z2210,(R (R Z6100 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z7322,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z504,(R (R Z4067 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1568 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),(R Z6616 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3066,(R (R Z7722 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u84 Z969 84),Z4346,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,Z5186,Z1828,Z1828⟩,⟨(R u49 Z2530 49),(R (R (R Z6883 u64 64) u123 123) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2089 45),Z5724,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2776,(R Z7145 u40 40),Z2776,Z2776⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R u29 Z1468 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2245,Z6244,Z2245,Z2245⟩,⟨Z2973,(R Z7354 u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4088 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5016 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2381,(R Z6696 u123 123),Z2381,Z2381⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7753 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4450,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1856,Z5503,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6994,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,(R Z4804 u72 72),Z1337,Z1337⟩,⟨Z2152,Z5800,Z2152,Z2152⟩,⟨(R u39 Z2801 39),Z7175,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1490 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z6440,Z2273,Z2273⟩,⟨Z2993,(R Z7381 u123 123),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4112 u12 12) u76 76),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1736,(R (R Z5040 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u80 Z2476 80),Z6766,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3208 u128 128),(R (R (R Z7796 u64 64) u123 123) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1114,Z4534,Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5547,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2633,Z7044,Z2633,Z2633⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3582,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1169 u24 24),Z4611,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1966,Z5605,Z1966,Z1966⟩,⟨(R u84 Z2673 84),Z7097,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z154,Z3793,Z154,Z154⟩,⟨Z1370,(R Z4847 u72 72),Z1370,Z1370⟩,⟨Z2185,Z6008,Z2185,Z2185⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7282 u64 64) u128 128),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z478,(R Z4040 u72 72),Z478,Z478⟩,⟨(R u93 Z1532 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),(R Z6564 u123 123),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3020,(R (R Z7626 u64 64) u128 128),Z3020,Z3020⟩⟩,⟨⟨(R u84 Z921 84),Z4182,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1811,Z5111,Z1811,Z1811⟩,⟨(R u113 Z2517 113),(R Z6857 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3331,(R (R (R Z7832 u64 64) u123 123) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1236 88),Z4706,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5670,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2754,Z7128,Z2754,Z2754⟩⟩,⟨⟨(R Z244 u77 77),Z3840,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1426,(R Z4898 u72 72),Z1426,Z1426⟩,⟨Z2217,Z6148,Z2217,Z2217⟩,⟨Z2947,Z7326,Z2947,Z2947⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4072 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5002 u12 12) u76 76),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2338 45),Z6636,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7732 u64 64) u123 123) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z979,Z4378,Z979,Z979⟩,⟨Z1838,Z5442,Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6906,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5749,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,(R (R (R Z7151 u40 40) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨(R u29 Z1472 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2253,Z6280,Z2253,Z2253⟩,⟨Z2979,(R (R Z7361 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4097 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5020 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6704 u123 123),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7765 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1039 84),Z4464,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z7002,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1345,(R Z4813 u72 72),Z1345,Z1345⟩,⟨Z2159,Z5842,Z2159,Z2159⟩,⟨(R u39 Z2807 39),Z7182,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z3976 u12 12) u72 72) u76 76),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1497 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2280,Z6500,Z2280,Z2280⟩,⟨Z2997,(R (R Z7521 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R (R Z4117 u12 12) u76 76),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1753,(R (R Z5044 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u49 Z2492 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3233 u64 64),(R (R Z7801 u40 40) u123 123),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),Z4542,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨(R Z2651 u20 20),Z7057,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1177 88),Z4619,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1971,Z5624,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z7101,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3800,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1384,(R Z4852 u72 72),Z1384,Z1384⟩,⟨Z2189,(R Z6024 u123 123),Z2189,Z2189⟩,⟨(R u88 Z2876 88),Z7307,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4047 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1536 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z6576,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3024,(R (R Z7696 u64 64) u128 128),Z3024,Z3024⟩⟩,⟨⟨Z927,Z4188,Z927,Z927⟩,⟨Z1815,Z5137,Z1815,Z1815⟩,⟨Z2522,Z6864,Z2522,Z2522⟩,⟨Z3339,(R (R (R Z7842 u64 64) u123 123) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4722,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2073,Z5696,Z2073,Z2073⟩,⟨Z2764,Z7133,Z2764,Z2764⟩⟩,⟨⟨Z259,Z3850,Z259,Z259⟩,⟨(R u84 Z1441 84),(R Z4903 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6184,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z2953,(R Z7330 u123 123),Z2953,Z2953⟩⟩,⟨⟨Z532,(R (R Z4078 u12 12) u76 76),Z532,Z532⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5007 u12 12) u76 76),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2358 109),(R (R Z6652 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,(R (R Z7740 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4406,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1848,Z5462,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6910,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1321,Z1321⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨Z2785,(R (R Z7157 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z295 u72 72),Z3878,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1476 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2264 u12 12),(R (R Z6400 u64 64) u128 128),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2985,Z7366,Z2985,Z2985⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4103 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5025 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6721,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3180 u64 64),(R Z7770 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4490,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1866,Z5527,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,(R Z4823 u72 72),Z1353,Z1353⟩,⟨Z2170,Z5863,Z2170,Z2170⟩,⟨Z2822,(R (R Z7226 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z406,(R Z3992 u72 72),Z406,Z406⟩,⟨(R u29 Z1502 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2291 u76 76),Z6520,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3003,(R (R Z7551 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4130,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,(R (R Z5048 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6813,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z7807 u40 40) u64 64) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z1128,Z4576,Z1128,Z1128⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨Z2659,Z7061,Z2659,Z2659⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1181 88),Z4660,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨Z2731,(R (R Z7106 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3820,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1409 u123 123),(R Z4858 u72 72),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2199,Z6060,Z2199,Z2199⟩,⟨(R Z2887 u128 128),Z7313,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z492,(R (R Z4062 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1555 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),(R Z6596 u123 123),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,(R Z7706 u40 40),Z3056,Z3056⟩⟩,⟨⟨(R Z960 u20 20),Z4334,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z5159,Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1273 29),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5706,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2772,Z7139,Z2772,Z2772⟩⟩,⟨⟨Z265,Z3856,Z265,Z265⟩,⟨(R u84 Z1448 84),(R (R Z4909 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6220,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z2962,Z7346,Z2962,Z2962⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4083 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5011 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6676,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7746 u40 40) u123 123),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u84 Z1024 84),Z4435,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1852,Z5476,Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z6984 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z1329,(R Z4757 u72 72),Z1329,Z1329⟩,⟨Z2146,Z5778,Z2146,Z2146⟩,⟨Z2794,(R (R Z7169 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u93 Z1485 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2268 u12 12),(R Z6420 u40 40),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2989,(R Z7372 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4107 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1712,(R (R Z5036 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3202,(R (R Z7786 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u93 Z1083 93),Z4506,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1870,Z5535,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,(R Z4831 u72 72),Z1357,Z1357⟩,⟨Z2176,Z5872,Z2176,Z2176⟩,⟨(R Z2836 u103 103),(R (R Z7256 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4006 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3009,(R (R Z7596 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4148,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R (R Z5052 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6839,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R (R (R Z7814 u40 40) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1134 88),Z4595,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1953,Z5584,Z1953,Z1953⟩,⟨(R u84 Z2664 84),(R Z7066 u123 123),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,Z4606,Z1148,Z1148⟩,⟨Z1961,Z5595,Z1961,Z1961⟩,⟨(R u84 Z2670 84),Z7089,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z1367,(R Z4842 u72 72),Z1367,Z1367⟩,⟨Z2182,Z5992,Z2182,Z2182⟩,⟨Z2841,Z7273,Z2841,Z2841⟩⟩,⟨⟨Z465,(R Z4030 u72 72),Z465,Z465⟩,⟨(R u93 Z1527 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),Z6544,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3017,(R (R Z7617 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R Z907 u20 20),Z4174,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z5088,Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R Z6848 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,(R (R Z7826 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1231 88),Z4682,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5666,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2748,Z7122,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1414,(R Z4886 u72 72),Z1414,Z1414⟩,⟨Z2211,Z6120,Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z7323,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R (R Z4068 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4999 u12 12) u76 76),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6625 u40 40) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,(R (R Z7726 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z970 84),Z4350,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1832,Z5191,Z1832,Z1832⟩,⟨(R u49 Z2531 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2107,Z5737,Z2107,Z2107⟩,⟨Z2777,(R Z7146 u40 40),Z2777,Z2777⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨(R u29 Z1469 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,Z6252,Z2247,Z2247⟩,⟨Z2975,Z7355,Z2975,Z2975⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4094 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5017 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2383 45),(R (R Z6697 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7754,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4452,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1857,Z5505,Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z6995,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3730,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R Z4810 u72 72),Z1341,Z1341⟩,⟨Z2156,Z5807,Z2156,Z2156⟩,⟨(R u39 Z2803 39),Z7177,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u79 Z343 79),Z3946,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1492 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2274,(R Z6444 u123 123),Z2274,Z2274⟩,⟨Z2994,(R (R Z7382 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4114 u12 12) u76 76),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1737,(R (R Z5041 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u80 Z2479 80),Z6770,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3209,(R Z7797 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R Z1116 u24 24),Z4536,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),Z5549,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2645,(R (R Z7052 u64 64) u128 128),Z2645,Z2645⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1170 u24 24),Z4612,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1967,Z5611,Z1967,Z1967⟩,⟨(R u84 Z2674 84),Z7098,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3794,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1375,(R Z4848 u72 72),Z1375,Z1375⟩,⟨Z2186,Z6012,Z2186,Z2186⟩,⟨Z2867,(R (R Z7286 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z480 u12 12),(R Z4042 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1533 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),(R (R Z6565 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3021,(R (R Z7629 u64 64) u128 128),Z3021,Z3021⟩⟩,⟨⟨(R u84 Z923 84),Z4184,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1812 u103 103),Z5114,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),(R Z6858 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,Z7834,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4712,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2067,Z5671,Z2067,Z2067⟩,⟨Z2757,(R Z7129 u40 40),Z2757,Z2757⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z4900 u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2219,(R Z6164 u123 123),Z2219,Z2219⟩,⟨Z2949,Z7327,Z2949,Z2949⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4074 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2339 45),Z6640,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3078 u64 64),(R Z7733 u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z980,Z4382,Z980,Z980⟩,⟨Z1845,Z5444,Z1845,Z1845⟩,⟨(R u113 Z2551 113),Z6907,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1309,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z5751,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2781,Z7153,Z2781,Z2781⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u29 Z1473 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2254,Z6284,Z2254,Z2254⟩,⟨Z2982,(R Z7362 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z671,(R (R Z4098 u12 12) u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5022 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7767 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1042,Z4466,Z1042,Z1042⟩,⟨Z1861,Z5516,Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z7003,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,(R Z4814 u72 72),Z1349,Z1349⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨Z2809,Z7184,Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z3978 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4967 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2282,Z6508,Z2282,Z2282⟩,⟨Z2998,(R (R Z7530 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z4118 u12 12) u76 76),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1755,(R (R Z5045 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),(R (R (R Z7802 u40 40) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),Z4546,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨(R Z2652 u20 20),Z7058,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1178 88),Z4620,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1972,Z5642,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7102,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3811,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1394,(R Z4855 u72 72),Z1394,Z1394⟩,⟨Z2194,(R (R Z6028 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u88 Z2879 88),Z7309,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z484,(R (R Z4050 u12 12) u76 76),Z484,Z484⟩,⟨Z1552,(R (R Z4989 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,(R Z7697 u40 40),Z3052,Z3052⟩⟩,⟨⟨Z934,Z4314,Z934,Z934⟩,⟨(R Z1817 u103 103),Z5146,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3341,(R (R (R Z7848 u64 64) u123 123) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4726,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5698,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2768,(R (R Z7136 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z261,Z3853,Z261,Z261⟩,⟨Z1443,(R (R Z4906 u12 12) u76 76),Z1443,Z1443⟩,⟨(R Z2237 u111 111),Z6192,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2958,(R (R Z7331 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4079 u12 12) u76 76),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1606,(R (R Z5008 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2359 109),Z6656,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3098,(R Z7741 u40 40),Z3098,Z3098⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4414,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1849,Z5463,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1322,Z1322⟩,⟨Z2138,Z5770,Z2138,Z2138⟩,⟨Z2787,Z7159,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1477 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2265 u12 12),Z6408,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2986,(R Z7368 u123 123),Z2986,Z2986⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4104 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5026 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6722,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3181 u64 64),(R (R (R Z7775 u40 40) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4494,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,Z5531,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z7016,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1354,(R Z4824 u72 72),Z1354,Z1354⟩,⟨Z2171,Z5865,Z2171,Z2171⟩,⟨Z2828,(R (R Z7247 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),(R Z3994 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2292 u76 76),Z6524,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3005,(R (R Z7556 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4134,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,(R (R Z5049 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2506 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7808 u40 40),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z1131,Z4584,Z1131,Z1131⟩,⟨(R Z1946 u40 40),Z5580,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2660,Z7062,Z2660,Z2660⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1184 88),Z4662,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1976,Z5652,Z1976,Z1976⟩,⟨Z2734,Z7118,Z2734,Z2734⟩⟩,⟨⟨Z194,Z3821,Z194,Z194⟩,⟨(R Z1410 u123 123),(R Z4864 u72 72),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2203,Z6068,Z2203,Z2203⟩,⟨(R u49 Z2895 49),Z7314,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R (R Z4063 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1557 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),(R (R Z6597 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3060,(R Z7708 u40 40),Z3060,Z3060⟩⟩,⟨⟨Z962,Z4342,Z962,Z962⟩,⟨Z1822,Z5164,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u72 72),Z5713,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2773,Z7140,Z2773,Z2773⟩⟩,⟨⟨Z267,Z3857,Z267,Z267⟩,⟨(R u84 Z1454 84),(R (R Z4910 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨Z2965,Z7347,Z2965,Z2965⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4084 u12 12) u76 76),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5012 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u123 123),(R (R (R Z7747 u40 40) u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u84 Z1025 84),Z4442,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1853,Z5489,Z1853,Z1853⟩,⟨Z2575,(R (R Z6991 u64 64) u128 128),Z2575,Z2575⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,(R Z4765 u72 72),Z1330,Z1330⟩,⟨Z2147,Z5785,Z2147,Z2147⟩,⟨(R u39 Z2795 39),(R (R Z7171 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 Z307 39),Z3883,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u93 Z1486 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z6424,Z2269,Z2269⟩,⟨Z2990,(R (R (R Z7376 u40 40) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4108 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1723,(R (R Z5037 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6756 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3205 u128 128),(R (R Z7790 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1091,Z4510,Z1091,Z1091⟩,⟨Z1871,Z5539,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,(R Z4835 u72 72),Z1358,Z1358⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨(R Z2837 u103 103),(R Z7257 u40 40),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4007 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),Z6533,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,(R (R Z7604 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4152,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1770 39),(R (R Z5053 u12 12) u76 76),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2510 113),(R Z6840 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R (R (R Z7816 u40 40) u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z1137 88),Z4596,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1954,Z5586,Z1954,Z1954⟩,⟨Z2665,Z7082,Z2665,Z2665⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1161,Z4607,Z1161,Z1161⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨Z2671,(R (R Z7094 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1368,(R Z4845 u72 72),Z1368,Z1368⟩,⟨Z2183,Z5996,Z2183,Z2183⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7277 u64 64) u128 128),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z466,(R Z4032 u72 72),Z466,Z466⟩,⟨(R u93 Z1530 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2305 45),Z6552,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,Z7618,Z3018,Z3018⟩⟩,⟨⟨Z908,Z4175,Z908,Z908⟩,⟨Z1799,Z5101,Z1799,Z1799⟩,⟨(R u113 Z2515 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R (R Z7829 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4686,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R (R u39 Z2000 39) u40 40),Z5668,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2749,(R Z7126 u123 123),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1417,(R Z4887 u72 72),Z1417,Z1417⟩,⟨Z2212,Z6132,Z2212,Z2212⟩,⟨(R Z2942 u123 123),(R Z7324 u40 40),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4070 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z6627 u40 40) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3068,(R (R Z7729 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u84 Z971 84),Z4362,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1833,Z5192,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6903,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z5743,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,(R Z7147 u40 40),Z2778,Z2778⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨(R u29 Z1470 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2248,Z6260,Z2248,Z2248⟩,⟨Z2976,Z7356,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4095 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5018 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6699 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7758 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4458,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1858,Z5507,Z1858,Z1858⟩,⟨(R u49 Z2586 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,(R Z4811 u72 72),Z1342,Z1342⟩,⟨Z2157,Z5810,Z2157,Z2157⟩,⟨(R u39 Z2804 39),Z7178,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2276,(R (R Z6448 u64 64) u128 128),Z2276,Z2276⟩,⟨Z2995,Z7383,Z2995,Z2995⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4115 u12 12) u76 76),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1749,(R (R Z5042 u12 12) u76 76),Z1749,Z1749⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6771 u40 40),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3211,(R Z7798 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R Z1117 u24 24),Z4538,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1917 109),Z5550,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2649,Z7054,Z2649,Z2649⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1172 u24 24),Z4616,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,Z5614,Z1968,Z1968⟩,⟨Z2675,(R Z7099 u40 40),Z2675,Z2675⟩⟩,⟨⟨(R Z164 u20 20),Z3797,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1380,(R Z4849 u72 72),Z1380,Z1380⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨(R u88 Z2870 88),(R (R Z7291 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4044 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1534 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),(R (R Z6567 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3022,(R (R Z7631 u64 64) u128 128),Z3022,Z3022⟩⟩,⟨⟨(R u84 Z924 84),Z4186,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1813 u103 103),Z5132,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),(R (R Z6861 u40 40) u123 123),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,(R (R Z7839 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4716,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2068,Z5690,Z2068,Z2068⟩,⟨Z2759,Z7130,Z2759,Z2759⟩⟩,⟨⟨Z249,Z3848,Z249,Z249⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4901 u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2224,(R (R Z6168 u64 64) u128 128),Z2224,Z2224⟩,⟨Z2950,Z7328,Z2950,Z2950⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4075 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5005 u12 12) u76 76),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2356 109),(R Z6648 u123 123),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,Z7734,Z3092,Z3092⟩⟩,⟨⟨Z988,Z4386,Z988,Z988⟩,⟨Z1846,Z5452,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z6908,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1310,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1310,Z1310⟩,⟨(R u109 Z2122 109),Z5752,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2782,Z7154,Z2782,Z2782⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨(R u29 Z1474 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2256,(R Z6288 u123 123),Z2256,Z2256⟩,⟨Z2983,Z7364,Z2983,Z2983⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4099 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5023 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6712 u64 64) u123 123) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7768 u64 64) u123 123) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4474,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1862,Z5518,Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,(R Z4815 u72 72),Z1350,Z1350⟩,⟨Z2165,Z5851,Z2165,Z2165⟩,⟨Z2817,(R Z7186 u123 123),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3980 u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1500,(R (R Z4968 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2285,Z6512,Z2285,Z2285⟩,⟨Z3000,(R (R Z7538 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4119 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1756,(R (R Z5046 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3235 u64 64),(R Z7803 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1122 88),Z4550,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1934,Z5570,Z1934,Z1934⟩,⟨(R Z2653 u20 20),Z7059,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1179 88),Z4655,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1973,Z5643,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z7103,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3813,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1407,(R Z4856 u72 72),Z1407,Z1407⟩,⟨Z2197,Z6035,Z2197,Z2197⟩,⟨(R u88 Z2882 88),Z7310,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4051 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1553,(R (R Z4990 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3054,(R (R Z7704 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z936,Z4322,Z936,Z936⟩,⟨Z1818,Z5147,Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R (R Z7851 u64 64) u123 123) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z4730,Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z5701,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2769,(R Z7137 u40 40),Z2769,Z2769⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R u84 Z1444 84),(R (R Z4907 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6200,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z2959,Z7343,Z2959,Z2959⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4080 u12 12) u76 76),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5009 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2360 109),(R Z6668 u123 123),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7742 u40 40),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4416,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1850,Z5464,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1323,Z1323⟩,⟨Z2144,Z5776,Z2144,Z2144⟩,⟨Z2789,(R (R Z7162 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1483 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2266 u12 12),Z6412,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2987,(R (R Z7369 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z696,(R (R Z4105 u12 12) u76 76),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5027 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6724,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7776,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4498,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,Z5532,Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z7017,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,(R Z4826 u72 72),Z1355,Z1355⟩,⟨Z2174,Z5868,Z2174,Z2174⟩,⟨Z2831,Z7248,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z415 1),(R Z4000 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1504 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2293 u76 76),(R Z6528 u123 123),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3006,(R (R Z7563 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4136,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,(R (R Z5050 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2507 113),(R Z6831 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7809 u40 40),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u88 Z1132 88),Z4588,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1948 u40 40),Z5581,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2662,Z7063,Z2662,Z2662⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z4664,Z1200,Z1200⟩,⟨(R u39 Z1990 39),Z5653,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2736,Z7119,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1411 u123 123),(R Z4866 u72 72),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2205,Z6084,Z2205,Z2205⟩,⟨Z2916,Z7315,Z2916,Z2916⟩⟩,⟨⟨Z502,(R (R Z4064 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1564 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3061,(R (R (R Z7711 u40 40) u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u84 Z967 84),Z4343,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1826,Z5180,Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5714,Z2083,Z2083⟩,⟨Z2774,Z7141,Z2774,Z2774⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨(R u84 Z1457 84),(R (R Z4911 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2243,(R Z6228 u123 123),Z2243,Z2243⟩,⟨Z2967,(R (R Z7352 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4086 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5014 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2364 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3103 u123 123) u128 128),Z7748,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4444,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1854,Z5498,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6992,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1332,(R Z4767 u72 72),Z1332,Z1332⟩,⟨Z2150,Z5788,Z2150,Z2150⟩,⟨Z2796,(R (R (R Z7172 u64 64) u123 123) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u39 Z310 39),Z3884,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1488 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2270,Z6432,Z2270,Z2270⟩,⟨Z2991,Z7377,Z2991,Z2991⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4110 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1734,(R (R Z5038 u12 12) u76 76),Z1734,Z1734⟩,⟨Z2472,Z6759,Z2472,Z2472⟩,⟨(R Z3206 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1095,Z4514,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2626 u123 123),(R (R Z7033 u64 64) u128 128),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,(R Z4836 u72 72),Z1359,Z1359⟩,⟨Z2178,Z5968,Z2178,Z2178⟩,⟨(R Z2838 u103 103),(R (R Z7264 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4022 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1508 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z6536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3012,(R Z7607 u40 40),Z3012,Z3012⟩⟩,⟨⟨Z883,Z4154,Z883,Z883⟩,⟨(R u39 Z1782 39),(R (R Z5054 u12 12) u76 76),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,(R (R (R (R Z7817 u40 40) u64 64) u123 123) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1138,Z4602,Z1138,Z1138⟩,⟨Z1956,Z5587,Z1956,Z1956⟩,⟨(R u84 Z2667 84),Z7085,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,Z4610,Z1167,Z1167⟩,⟨Z1963,Z5601,Z1963,Z1963⟩,⟨(R u84 Z2672 84),Z7096,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z148,Z3774,Z148,Z148⟩,⟨Z1369,(R Z4846 u72 72),Z1369,Z1369⟩,⟨Z2184,Z6004,Z2184,Z2184⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z7278,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z476,(R Z4035 u72 72),Z476,Z476⟩,⟨(R u93 Z1531 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),Z6556,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3019,(R (R Z7622 u64 64) u128 128),Z3019,Z3019⟩⟩,⟨⟨(R u84 Z920 84),Z4176,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,Z5110,Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R Z6856 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R (R Z7831 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4702,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5669,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2750,(R (R Z7127 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3833,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1420,(R Z4888 u72 72),Z1420,Z1420⟩,⟨Z2215,Z6136,Z2215,Z2215⟩,⟨Z2946,Z7325,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4071 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3072,(R (R Z7731 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u84 Z972 84),Z4366,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1834,Z5430,Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6904,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5746,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2779,(R Z7148 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨(R u29 Z1471 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2250,Z6276,Z2250,Z2250⟩,⟨Z2978,(R Z7360 u123 123),Z2978,Z2978⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4096 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1659,(R (R Z5019 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u45 Z2385 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7762 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4462,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1859,Z5508,Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R Z7001 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1343,(R Z4812 u72 72),Z1343,Z1343⟩,⟨Z2158,Z5815,Z2158,Z2158⟩,⟨(R u39 Z2806 39),Z7181,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z354,(R (R (R Z3975 u12 12) u72 72) u76 76),Z354,Z354⟩,⟨(R u93 Z1495 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2279,Z6496,Z2279,Z2279⟩,⟨Z2996,(R (R Z7387 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z4116 u12 12) u76 76),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1751,(R (R Z5043 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6774,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3232 u64 64),(R Z7799 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),Z4539,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),Z5552,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2650 u20 20),Z7055,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1175 88),Z4618,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7100,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3799,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1382,(R Z4850 u72 72),Z1382,Z1382⟩,⟨Z2188,Z6020,Z2188,Z2188⟩,⟨(R u88 Z2873 88),(R (R (R Z7292 u64 64) u123 123) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4046 u72 72),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,(R Z7689 u40 40),Z3023,Z3023⟩⟩,⟨⟨Z926,Z4187,Z926,Z926⟩,⟨(R Z1814 u103 103),Z5135,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R (R Z7841 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨(R u88 Z1242 88),Z4718,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2070,Z5695,Z2070,Z2070⟩,⟨Z2763,Z7131,Z2763,Z2763⟩⟩,⟨⟨Z258,Z3849,Z258,Z258⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z4902 u72 72),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨Z2952,Z7329,Z2952,Z2952⟩⟩,⟨⟨Z512,(R (R Z4077 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1594 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,Z7735,Z3093,Z3093⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4402,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1847,Z5459,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6909 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1315,Z1315⟩,⟨Z2133,Z5760,Z2133,Z2133⟩,⟨Z2783,(R Z7156 u123 123),Z2783,Z2783⟩⟩,⟨⟨(R Z294 u72 72),Z3877,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1475 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2259,(R (R Z6292 u64 64) u128 128),Z2259,Z2259⟩,⟨Z2984,Z7365,Z2984,Z2984⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4102 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5024 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z6714,Z2435,Z2435⟩,⟨Z3158,(R Z7769 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z1065,Z4478,Z1065,Z1065⟩,⟨Z1865,Z5521,Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R Z7009 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1351,(R Z4822 u72 72),Z1351,Z1351⟩,⟨Z2166,Z5861,Z2166,Z2166⟩,⟨Z2820,(R (R Z7214 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z3990 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1501 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2290 u76 76),Z6516,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3002,(R (R (R Z7545 u40 40) u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4120 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R (R Z5047 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2502 49),Z6809,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7806 u40 40) u123 123),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u88 Z1125 88),Z4554,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨(R Z2654 u20 20),(R Z7060 u40 40),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1180 88),Z4656,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1974,Z5646,Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z7105 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3818,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1408 u123 123),(R Z4857 u72 72),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2198,Z6052,Z2198,Z2198⟩,⟨(R u88 Z2885 88),Z7311,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z491,(R (R Z4052 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1554 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6592,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3055,(R Z7705 u40 40),Z3055,Z3055⟩⟩,⟨⟨(R Z959 u20 20),Z4326,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1820,Z5156,Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,(R (R (R Z7852 u64 64) u123 123) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),Z4732,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5705,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2770,Z7138,Z2770,Z2770⟩⟩,⟨⟨Z263,Z3855,Z263,Z263⟩,⟨Z1446,(R (R Z4908 u12 12) u76 76),Z1446,Z1446⟩,⟨(R (R Z2240 u111 111) u123 123),Z6216,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z2961,Z7344,Z2961,Z2961⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R (R Z4082 u12 12) u76 76),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5010 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7743 u40 40),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u84 Z1023 84),Z4418,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z5469,Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z6963 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨Z1327,(R Z4754 u72 72),Z1327,Z1327⟩,⟨Z2145,Z5777,Z2145,Z2145⟩,⟨(R u39 Z2793 39),(R Z7168 u123 123),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z299 u72 72),Z3881,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1484 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2267 u12 12),Z6416,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2988,(R Z7371 u40 40),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4106 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5028 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3183,(R (R Z7781 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1082 93),Z4502,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,Z5533,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,(R Z4827 u72 72),Z1356,Z1356⟩,⟨Z2175,Z5871,Z2175,Z2175⟩,⟨(R Z2834 u103 103),(R Z7249 u40 40),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4002 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2294 u76 76),(R (R Z6529 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3008,(R (R Z7587 u64 64) u128 128),Z3008,Z3008⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4146,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R (R Z5051 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2508 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R (R (R Z7811 u40 40) u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1133 88),Z4594,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1951,Z5583,Z1951,Z1951⟩,⟨(R u84 Z2663 84),Z7064,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4666,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u39 Z1996 39),Z5658,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2743,(R Z7120 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1412 u123 123),(R Z4869 u72 72),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2209,(R Z6096 u123 123),Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z7321,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,(R (R Z4066 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1566 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),(R Z6612 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3062,(R (R Z7717 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u84 Z968 84),Z4344,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1827,Z5182,Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5716,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,(R Z7143 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z271,Z3860,Z271,Z271⟩,⟨(R Z1462 u76 76),(R (R Z4912 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2244,(R (R Z6232 u64 64) u128 128),Z2244,Z2244⟩,⟨Z2970,Z7353,Z2970,Z2970⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4087 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5015 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2365 109),Z6692,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3104 u128 128),Z7749,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4446,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1855,Z5499,Z1855,Z1855⟩,⟨(R u49 Z2577 49),(R Z6993 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1336,(R Z4799 u72 72),Z1336,Z1336⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨(R u39 Z2797 39),Z7174,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z321 u15 15),Z3885,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1489 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2271,Z6436,Z2271,Z2271⟩,⟨Z2992,Z7378,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4111 u12 12) u76 76),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1735,(R (R Z5039 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u80 Z2474 80),(R (R Z6763 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3207 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1101,Z4518,Z1101,Z1101⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5541,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2628,Z7040,Z2628,Z2628⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,(R Z4837 u72 72),Z1360,Z1360⟩,⟨Z2179,Z5980,Z2179,Z2179⟩,⟨(R Z2839 u103 103),(R Z7267 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4024 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1509 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2300 45),(R Z6540 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3015,(R (R (R Z7611 u40 40) u64 64) u128 128),Z3015,Z3015⟩⟩,⟨⟨(R Z904 u20 20),Z4156,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u39 Z1783 39),(R (R Z5055 u12 12) u76 76),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2512 113),Z6843,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z7818,Z3324,Z3324⟩⟩,⟨⟨Z1139,Z4603,Z1139,Z1139⟩,⟨Z1957,Z5588,Z1957,Z1957⟩,⟨Z2668,Z7086,Z2668,Z2668⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28547 ok28547)
