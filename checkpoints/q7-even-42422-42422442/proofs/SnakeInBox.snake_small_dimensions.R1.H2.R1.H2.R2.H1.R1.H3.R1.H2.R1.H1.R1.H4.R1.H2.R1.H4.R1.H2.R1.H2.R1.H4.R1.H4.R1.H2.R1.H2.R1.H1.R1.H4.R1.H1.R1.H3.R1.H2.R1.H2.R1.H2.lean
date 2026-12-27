import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s21575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335392) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 882790748243132424) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 107762072190996) (lf 130305886871693) (lf 130305886871693)) (lf 9445881521099197104318)) (node (node (lf 9740205152082650513412) (lf 756690504942682140) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 747682760227078164) (lf 12148170899) (lf 12148170899)) (node (lf 1826971) (lf 17181573200) (lf 1826971) (lf 1826971)) (lf 3178809)) (node (node (lf 44533509398541) (lf 774711499716657192) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526441) (lf 1130531060825522212) (lf 12953526441) (lf 12953526441)) (lf 7852564517) (lf 3195245)) (node (node (lf 990895282651873428) (lf 12080283700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197728441) (lf 140754334285892) (lf 141300197728441) (lf 141300197728441)) (lf 17114718443) (lf 107213658685480))) (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 698139315498287116) (lf 128104447385737) (lf 128104447385737)) (node (lf 5033746447) (lf 11006246948) (lf 5033746447) (lf 5033746447)) (lf 3547567)) (node (node (lf 1155085) (lf 9371810766343270563868) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 747682760361295894) (lf 134702859460773) (lf 134702859460773)) (node (lf 761885) (lf 1044925280483147812) (lf 761885) (lf 761885)) (lf 3293509)) (node (node (lf 7748434236364146507923) (lf 112161460944936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 1071947981182058534) (lf 2056383) (lf 2056383)) (lf 7986864231) (lf 3441021)) (node (node (lf 1351843) (lf 12214517814) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 1071971070926241872) (lf 46734412161093) (lf 46734412161093)) (lf 69826975260759) (lf 94568939421740))) (node (node (node (lf 13221568645) (lf 9371756716550672252944) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1044920335097200652) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 135251071254566) (lf 53331750395921) (lf 53331750395921)) (lf 3277079)) (node (node (lf 112709673787525) (lf 92369580261406) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730988573316399126) (lf 1269808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556818524) (lf 1062950674377408560) (lf 193520556818524) (lf 193520556818524)) (lf 3391829)) (node (node (lf 47832447049751) (lf 864785692092792876) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 138004547862576) (lf 4094009373) (lf 4094009373)) (lf 9076870068535266164902) (lf 918813493921603600)) (node (node (lf 125906229502117) (lf 786504) (lf 125906229502117) (lf 125906229502117)) (node (lf 15436669122) (lf 1099009161364930670) (lf 15436669122) (lf 15436669122)) (lf 17249001705) (lf 107214598111286))) (node (node (node (lf 4765048839) (lf 112159850332176) (lf 4765048839) (lf 4765048839)) (node (lf 104465014505614) (lf 85221681004558) (lf 104465014505614) (lf 104465014505614)) (node (lf 47834326425623) (lf 17181376568) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 9961376916589078724614) (lf 864777995645616158) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 106115288719541) (lf 15973179502) (lf 106115288719541) (lf 106115288719541)) (lf 1892547) (lf 3473761)) (node (node (lf 1515657) (lf 139649520484396) (lf 1515657) (lf 1515657)) (node (lf 1581247) (lf 140754334187576) (lf 1581247) (lf 1581247)) (lf 1941613) (lf 774706001822973982)) (node (node (lf 12282290311) (lf 17046683744) (lf 12282290311) (lf 12282290311)) (node (lf 876619) (lf 78074720927756) (lf 876619) (lf 876619)) (lf 2056427) (lf 589859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046986878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 936833943771676680) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886822541) (lf 135249863294996) (lf 130305886822541) (lf 130305886822541)) (lf 3162371)) (node (node (lf 11342520455) (lf 7527046286976412385308) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 1130511268542185492) (lf 16308920467) (lf 16308920467)) (node (lf 1663131) (lf 134156257230956) (lf 1663131) (lf 1663131)) (lf 3391803)) (node (node (lf 79724190736521) (lf 94569274638376) (lf 79724190736521) (lf 79724190736521)) (node (lf 499739) (lf 91269867372582) (lf 499739) (lf 499739)) (lf 15638241445) (lf 3162479)) (node (node (lf 10551960982613777399830) (lf 12080382004) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 1062958374113345606) (lf 140750441922748) (lf 140750441922748)) (lf 7986913395) (lf 13087604776))) (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 16845471756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449665551) (lf 114360215797796) (lf 7449665551) (lf 7449665551)) (lf 3293449)) (node (node (lf 42334217707533) (lf 10469670940) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 1130504671606538262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794719) (lf 8560118002699601379364) (lf 794719) (lf 794719)) (lf 3293511)) (node (node (lf 46731190509573) (lf 139649252048936) (lf 46731190509573) (lf 46731190509573)) (node (lf 1400987) (lf 1107976778201088038) (lf 1400987) (lf 1400987)) (lf 7986798631) (lf 3359103)) (node (node (lf 1351717) (lf 918839882737614912) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 140754334384208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17114783987) (lf 13087637548))) (node (node (node (lf 11074183301) (lf 819734303461523472) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1071941932861472780) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027423888) (lf 13288128560) (lf 14027423888) (lf 14027423888)) (lf 3522845)) (node (node (lf 95118293049477) (lf 774706003769131038) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 16845832248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1062977062656868400) (lf 843877) (lf 843877)) (lf 3359063)) (node (node (lf 12282159251) (lf 94563637723180) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 17181925424) (lf 12953559213) (lf 12953559213)) (lf 13282128667113555558440) (lf 107212048171024)) (node (node (lf 8412526037914533249156) (lf 112156629188684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126457193447558) (lf 90169080578056) (lf 126457193447558) (lf 126457193447558)) (lf 17248985321) (lf 100062001127478))) (node (node (node (lf 10134610055) (lf 9664380944) (lf 10134610055) (lf 10134610055)) (node (lf 130854635749518) (lf 1130511268139532302) (lf 130854635749518) (lf 130854635749518)) (node (lf 12618104422856248672326) (lf 129755526299716) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326247)) (node (node (lf 9731956871) (lf 918821191039942686) (lf 9731956871) (lf 9731956871)) (node (lf 12953526455) (lf 16510050422) (lf 12953526455) (lf 12953526455)) (lf 1990851) (lf 3162467)) (node (node (lf 253979) (lf 9371765743541136310324) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 1130517868833275972) (lf 12819292319) (lf 12819292319)) (lf 13429720636300764741676) (lf 89620801552414)) (node (node (lf 26940786663461) (lf 698136016694919176) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053954476615417994) (lf 101164465455116) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 208914994659388) (lf 112156629106755)))) (node (node (node (node (lf 1335429) (lf 702640711539064848) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 1130533257969762312) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 108861718052886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260675)) (node (node (lf 11342585993) (lf 810733699665920028) (lf 11342585993) (lf 11342585993)) (node (lf 31339638464533) (lf 1044920335634071572) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321741) (lf 135256305746036) (lf 6510321741) (lf 6510321741)) (lf 3473729)) (node (node (lf 79724123619464) (lf 819747496795750440) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564861) (lf 882796796832153638) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 3309941)) (node (node (lf 999886538786652302) (lf 105565330604086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 1098987171132375110) (lf 581699) (lf 581699)) (lf 2007157) (lf 878300894926897196))) (node (node (node (lf 2483134469) (lf 774698306382430224) (lf 2483134469) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 85221546786828) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436448841) (lf 17181212708) (lf 5436448841) (lf 5436448841)) (lf 3244301)) (node (node (lf 86321394720907) (lf 1144000075715493916) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 1130531059885998102) (lf 1499191) (lf 1499191)) (node (lf 8523604055) (lf 828753594659766310) (lf 8523604055) (lf 8523604055)) (lf 3440973)) (node (node (lf 12147925139) (lf 7527082324569524437036) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 107762541953072) (lf 1548349) (lf 1548349)) (lf 15638257863) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 12885590080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112163408068740) (lf 1130534363923857512) (lf 112163408068740) (lf 112163408068740)) (lf 16577781943) (lf 918833285130903604))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 1107970729880502284) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 16375513136) (lf 16309182611) (lf 16309182611)) (lf 3490079)) (node (node (lf 6346382602072256233604) (lf 810734800117071902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651826838) (lf 13288824902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876611) (lf 7674728341350577111096) (lf 876611) (lf 876611)) (lf 3490135)) (node (node (lf 100615985488007) (lf 918828887755554860) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 1130512370469748792) (lf 12684992669) (lf 12684992669)) (lf 15638257833) (lf 756694358065217564)) (node (node (lf 10847144912192706764834) (lf 6443155540) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874311) (lf 107761266884616) (lf 57729796874311) (lf 57729796874311)) (lf 2007225) (lf 918839882200670272))) (node (node (node (lf 13355901063) (lf 6346391615862070296604) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 1044920335231418382) (lf 35737416605713) (lf 35737416605713)) (node (lf 761883) (lf 127556637229126) (lf 761883) (lf 761883)) (lf 3211569)) (node (node (lf 711647915559436422) (lf 86867190644766) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1515703) (lf 747687708499165220) (lf 1515703) (lf 1515703)) (lf 7315726437) (lf 3309923)) (node (node (lf 1269899) (lf 9371810779537410097204) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 1130533261996294212) (lf 17114325151) (lf 17114325151)) (lf 130307833233580) (lf 10940039198)) (node (node (lf 31339370061863) (lf 16845438984) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 129751768203276) (lf 59928551710733) (lf 59928551710733)) (lf 69826975227999) (lf 6443139139)))) (node (node (node (node (lf 1597575) (lf 6715326490739862650896) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 1130538755527983112) (lf 128105521160359) (lf 128105521160359)) (node (lf 7449747527) (lf 828744798566744086) (lf 7449747527) (lf 7449747527)) (lf 3416479)) (node (node (lf 5033271307) (lf 819740899725983772) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337364) (lf 1130537656821645332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761941) (lf 6789149506826970382372) (lf 761941) (lf 761941)) (lf 3178821)) (node (node (lf 1543675923) (lf 918826688061177896) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 936839992360697894) (lf 2056381) (lf 2056381)) (lf 7449944167) (lf 3219847)) (node (node (lf 303139) (lf 112162400469046) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 140754334302278) (lf 1630403) (lf 1630403)) (lf 16443662517) (lf 107213927022636))) (node (node (node (lf 4630814725) (lf 7084360451406527102992) (lf 4630814725) (lf 4630814725)) (node (lf 1400971) (lf 1130511268005314572) (lf 1400971) (lf 1400971)) (node (lf 5436416017) (lf 108862791794726) (lf 5436416017) (lf 5436416017)) (lf 3457297)) (node (node (lf 112710479093899) (lf 6641584558137745408030) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 140754333909014) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523603999) (lf 8560118003799113007142) (lf 8523603999) (lf 8523603999)) (lf 3359055)) (node (node (lf 99516339626117) (lf 9371756731943835041836) (lf 99516339626117) (lf 99516339626117)) (node (lf 532541) (lf 114359611818032) (lf 532541) (lf 532541)) (lf 16040911015) (lf 810727102260609040)) (node (node (lf 99517145063557) (lf 139650862661696) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839069255) (lf 1071986464089030764) (lf 5839069255) (lf 5839069255)) (lf 17249001717) (lf 107214464090164))) (node (node (node (lf 1543626759) (lf 9664266256) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 10403037198) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 108863999754296) (lf 64327135043605) (lf 64327135043605)) (lf 3227941)) (node (node (lf 7527046286980775231620) (lf 819741999371829278) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558569) (lf 15570526312) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876163) (lf 7674737355146901635140) (lf 1876163) (lf 1876163)) (lf 3473755)) (node (node (lf 1237129) (lf 1144008871808499756) (lf 1237129) (lf 1237129)) (node (lf 4228309023) (lf 1071957876786708536) (lf 4228309023) (lf 4228309023)) (lf 7315742763) (lf 10940022812)) (node (node (lf 12282306727) (lf 17046683732) (lf 12282306727) (lf 12282306727)) (node (lf 44535120437257) (lf 17180983304) (lf 44535120437257) (lf 44535120437257)) (lf 1908921) (lf 13087801408))) (node (node (node (lf 40134926016521) (lf 86871887822876) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 1130534357884059662) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 127557308317776) (lf 2056413) (lf 2056413)) (lf 3195187)) (node (node (lf 26939175854089) (lf 1144001175227121694) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622761) (lf 882795697320525860) (lf 12416622761) (lf 12416622761)) (lf 7852630117) (lf 3228009)) (node (node (lf 85837127663780156267462668) (lf 918833285802065972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 1130537660042870852) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 130307430383788) (lf 810740302842593320)) (node (node (lf 57728185999399) (lf 85221278351368) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 114358739402766) (lf 59928551661581) (lf 59928551661581)) (lf 1720444884026638398) (lf 704579))))) (node (node (node (node (node (lf 286725) (lf 786499) (lf 286725) (lf 286725)) (node (lf 31338833158153) (lf 1130511267736879112) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 108861583835156) (lf 130306155323589) (lf 130306155323589)) (lf 9408965512754617893054)) (node (node (lf 9740205152083120300038) (lf 92369446043676) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308936883) (lf 1130494775867523092) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 129757942218856) (lf 2056403) (lf 2056403)) (lf 3211577)) (node (node (lf 44533509398537) (lf 7527046293573482151976) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581241) (lf 1062939682415673380) (lf 1581241) (lf 1581241)) (lf 6778560549) (lf 3244397)) (node (node (lf 990895282651873420) (lf 1144013269855010868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 936857584546742342) (lf 106115624304824) (lf 106115624304824)) (lf 17114718439) (lf 107213658783784))) (node (node (node (lf 7158066364012550996100) (lf 9371657637358869921808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 698140415009931276) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449698319) (lf 101166076067876) (lf 7449698319) (lf 7449698319)) (lf 3178761)) (node (node (lf 24740957888523) (lf 918820091528314908) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322458773) (lf 1130494776001740822) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832738461) (lf 1062939679261065252) (lf 14832738461) (lf 14832738461)) (lf 3342661)) (node (node (lf 1220629) (lf 11274977320) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 1130534359494672422) (lf 1466539) (lf 1466539)) (lf 7449927751) (lf 3473789)) (node (node (lf 1368227) (lf 12214599734) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 1098992668690514000) (lf 55531042086981) (lf 55531042086981)) (lf 69826975260727) (lf 94563637682220))) (node (node (node (lf 10000375941) (lf 7084369458605781860368) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 1130531059214909452) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 17181229094) (lf 53331750363153) (lf 53331750363153)) (lf 3375389)) (node (node (lf 95118293082253) (lf 6641602572536254922782) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 2056240) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348688) (lf 1107986671322202160) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424597)) (node (node (lf 10256632915856606773254) (lf 864785692898099244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 130852286480432) (lf 499757) (lf 499757)) (lf 1908841) (lf 918841536031588368)) (node (node (lf 6641602578041397330052) (lf 17046683720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356253318) (lf 1108016360619688046) (lf 13356253318) (lf 13356253318)) (lf 2105591) (lf 100066497560630))) (node (node (node (lf 9597689991) (lf 9371864802941729341456) (lf 9597689991) (lf 9597689991)) (node (lf 130854635782310) (lf 137998239137806) (lf 130854635782310) (lf 130854635782310)) (node (lf 65426781003799) (lf 108864805060676) (lf 65426781003799) (lf 65426781003799)) (lf 3211559)) (node (node (lf 87420906365067) (lf 105563719991326) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107974313) (lf 16846274670) (lf 101717107974313) (lf 101717107974313)) (lf 1892515) (lf 3490145)) (node (node (lf 101165137297544) (lf 7527091336166825705524) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575583) (lf 891820488761327684) (lf 12953575583) (lf 12953575583)) (lf 7315742797) (lf 810734798842003486)) (node (node (lf 15503646887) (lf 138004279394331) (lf 15503646887) (lf 15503646887)) (node (lf 614411) (lf 90169349013516) (lf 614411) (lf 614411)) (lf 7852630109) (lf 1597512)))) (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 1044920334828765192) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898132676) (lf 17181081620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3187075)) (node (node (lf 9731907717) (lf 94568469331996) (lf 9731907717) (lf 9731907717)) (node (lf 8929043885775664726162) (lf 891797948303196180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956932425629850) (lf 135255768875116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 114908697059469) (lf 810740296735686696) (lf 114908697059469) (lf 114908697059469)) (node (lf 516139) (lf 137999849750566) (lf 516139) (lf 516139)) (lf 16443613413) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 139650057355316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922744) (lf 1130533262130511942) (lf 140750441922744) (lf 140750441922744)) (lf 16577896691) (lf 810742494416699427))) (node (node (node (lf 2483101701) (lf 6641602564839673528336) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 738675560435449868) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322848423588385046542) (lf 127554355527716) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 3326217)) (node (node (lf 24740957888517) (lf 1144000075715477532) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002839869819446395028) (lf 1130511268676403222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523620447) (lf 8707691955289546227748) (lf 8523620447) (lf 8523620447)) (lf 3342663)) (node (node (lf 46732801187861) (lf 6715425585324827770924) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056363) (lf 1130538757541249062) (lf 2056363) (lf 2056363)) (lf 6912794663) (lf 3383707)) (node (node (lf 29140078370853) (lf 918839883542921280) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 1062977065811017832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577880247) (lf 819754099167117364))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 1130534357749841932) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712272) (lf 13959299120) (lf 1712272) (lf 1712272)) (lf 3359007)) (node (node (lf 112710479093893) (lf 94568603549726) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 13153894427) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827459) (lf 140753058463792) (lf 827459) (lf 827459)) (lf 3408215)) (node (node (lf 10671546503) (lf 94563771940908) (lf 10671546503) (lf 10671546503)) (node (lf 12953559197) (lf 882806692436803640) (lf 12953559197) (lf 12953559197)) (lf 13282128667113555558440) (lf 9663963152)) (node (node (lf 8412526040113556504708) (lf 13690912844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 91268592222216) (lf 44535120453701) (lf 44535120453701)) (lf 2105589) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 9664462864) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176328683662) (lf 891797947900542990) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12617996332616565440534) (lf 135253084520516) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3326251)) (node (node (lf 10671497359) (lf 918821191174160414) (lf 10671497359) (lf 10671497359)) (node (lf 12953526455) (lf 16846340214) (lf 12953526455) (lf 12953526455)) (lf 1990819) (lf 3195235)) (node (node (lf 1286299) (lf 864790089333997620) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 1044942876092203076) (lf 17114325175) (lf 17114325175)) (lf 130307900154029) (lf 86867056287774)) (node (node (lf 31338833174565) (lf 1130481580922486792) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 107761535320076) (lf 1679437) (lf 1679437)) (lf 208914457788476) (lf 13691805772)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 1071941932593037320) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 127553416003606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293443)) (node (node (lf 756683911430455428) (lf 810733700471226396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64325255864357) (lf 1130531059751780372) (lf 64325255864357) (lf 64325255864357)) (node (lf 794717) (lf 17181868148) (lf 794717) (lf 794717)) (lf 3506497)) (node (node (lf 936828446616682632) (lf 100066832859176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548467) (lf 1130511269750145062) (lf 1548467) (lf 1548467)) (lf 16443547813) (lf 3252619)) (node (node (lf 999903581552459926) (lf 918834384642572342) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 1130537660177088582) (lf 614467) (lf 614467)) (lf 7852679253) (lf 864785697394393132))) (node (node (node (lf 4630618117) (lf 774698307187736592) (lf 4630618117) (lf 4630618117)) (node (lf 1417387) (lf 828747552983023628) (lf 1417387) (lf 1417387)) (node (lf 6510223437) (lf 11140464678) (lf 6510223437) (lf 6510223437)) (lf 3293453)) (node (node (lf 95117487743115) (lf 10469769244) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796951) (lf 1130533258909286422) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376054815) (lf 1044926379994775590) (lf 6376054815) (lf 6376054815)) (lf 3457357)) (node (node (lf 10537312389) (lf 810742496564248620) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 138001863180336) (lf 4362575925) (lf 4362575925)) (lf 15638257831) (lf 3539327)) (node (node (lf 99517413531813) (lf 1144019866924777536) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 1130537662458789992) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140204310421687) (lf 98961684193332))) (node (node (node (lf 1543577607) (lf 9371810759746200797200) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 140754333827084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133055068520594) (lf 16509747248) (lf 133055068520594) (lf 133055068520594)) (lf 3522847)) (node (node (lf 7526974222789667537028) (lf 98966650126366) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515577) (lf 16845946950) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 1153030368606601272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359067)) (node (node (lf 819742003734659206) (lf 112161729380396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 936849887965347896) (lf 4362592311) (lf 4362592311)) (lf 128108541542568) (lf 878301993364799516)) (node (node (lf 10847144904496058220550) (lf 704596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453641) (lf 108860778528776) (lf 44535120453641) (lf 44535120453641)) (lf 2105577) (lf 105558753960000))) (node (node (node (lf 13356032135) (lf 6641539521041959993372) (lf 13356032135) (lf 13356032135)) (node (lf 35737416572945) (lf 1130531059349127182) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765570287955020955674) (lf 134153707094086) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3244337)) (node (node (lf 1187857) (lf 10603888670) (lf 1187857) (lf 1187857)) (node (lf 106115288703145) (lf 90170355744804) (lf 106115288703145) (lf 106115288703145)) (lf 7852597349) (lf 3342691)) (node (node (lf 1286173) (lf 98961684234292) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1071964473856475204) (lf 1581121) (lf 1581121)) (lf 1067481769849749676) (lf 13087522846)) (node (node (lf 26940786663433) (lf 738675560167014408) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 135249326424076) (lf 59928820162629) (lf 59928820162629)) (lf 69826975227967) (lf 13087014996)))) (node (node (node (node (lf 1204363) (lf 7084261372214724771856) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 140754333794312) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436399631) (lf 1107967979624464406) (lf 5436399631) (lf 5436399631)) (lf 3449251)) (node (node (lf 9597722763) (lf 100066027552796) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 140754333892628) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820701) (lf 8560036937906308562980) (lf 6241820701) (lf 6241820701)) (lf 3195205)) (node (node (lf 3422740499) (lf 92364614467624) (lf 3422740499) (lf 3422740499)) (node (lf 1564851) (lf 1044926383417786406) (lf 1564851) (lf 1564851)) (lf 7986815079) (lf 3375485)) (node (node (lf 319523) (lf 9371864823832450269238) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1044949473161969744) (lf 1663171) (lf 1663171)) (lf 16443547829) (lf 918828887084204067))) (node (node (node (lf 9463472261) (lf 7527082309176361648144) (lf 9463472261) (lf 9463472261)) (node (lf 1925291) (lf 891797947766325260) (lf 1925291) (lf 1925291)) (node (lf 6510223377) (lf 114360350015526) (lf 6510223377) (lf 6510223377)) (lf 3522833)) (node (node (lf 112711552835723) (lf 756691604454309918) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258007) (lf 11007123492) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587295) (lf 1153049059096592422) (lf 17114587295) (lf 17114587295)) (lf 3408207)) (node (node (lf 810733704834072708) (lf 819749695819005996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 127553751547952) (lf 4094074925) (lf 4094074925)) (lf 16577781959) (lf 819744752043212816)) (node (node (lf 125906229469349) (lf 112155823800392) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912925767) (lf 1130534364192292972) (lf 6912925767) (lf 6912925767)) (lf 16577896681) (lf 12080021539))) (node (node (node (lf 2617368583) (lf 1143993478645612560) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 738675560569667598) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308438262509879364) (lf 127555697705016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3260709)) (node (node (lf 7527046286980976582788) (lf 819742000042917918) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737953542185) (lf 16846225512) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876131) (lf 8560226106682844512324) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 12416360585) (lf 94564443144236) (lf 12416360585) (lf 12416360585)) (node (lf 8523341879) (lf 1130534360702631992) (lf 8523341879) (lf 8523341879)) (lf 16040960235) (lf 10469531676)) (node (node (lf 11342766215) (lf 786518) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (lf 1153056760913526968) (lf 112163272884296))) (node (node (node (lf 9740061023700435124228) (lf 9371657643955939688476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691421747) (lf 1098963530759962638) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 129756331606096) (lf 1810587) (lf 1810587)) (lf 3277107)) (node (node (lf 44531361898505) (lf 10603986974) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 891802896575283236) (lf 12416622761) (lf 12416622761)) (lf 7315693637) (lf 3309929)) (node (node (lf 103914386137229) (lf 112162266251316) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702576) (lf 1107993270875504708) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1957999) (lf 819747494782369827)) (node (node (lf 57727112241161) (lf 137997836484616) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 127552879132686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141304358887647) (lf 1597526))))) (node (node (node (node (node (lf 548871) (lf 1597536) (lf 548871) (lf 548871)) (node (lf 57728185999397) (lf 891797947497889800) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 114359142055956) (lf 114912724033677) (lf 114912724033677)) (lf 17249067201)) (node (node (lf 9740205152083120300036) (lf 9371702679952213475356) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282388627) (lf 85222083657748) (lf 12282388627) (lf 12282388627)) (node (lf 1728667) (lf 135255500439656) (lf 1728667) (lf 1728667)) (lf 3309881)) (node (node (lf 10035389090457605750796) (lf 774711500521963560) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515689) (lf 1071946881670430756) (lf 1515689) (lf 1515689)) (lf 15906709733) (lf 3309933)) (node (node (lf 8117414155484147122316) (lf 98962489655348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 1044943975603830854) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139654017663206) (lf 11274616867))) (node (node (node (lf 1089541) (lf 756683907067609104) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 1130485979237498892) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862215) (lf 107763145932836) (lf 7449862215) (lf 7449862215)) (lf 3211529)) (node (node (lf 24740957921293) (lf 112160655638556) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936804533563976614036) (lf 85222217875478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832730268) (lf 1098968476816900132) (lf 14832730268) (lf 14832730268)) (lf 3162439)) (node (node (lf 46731190509587) (lf 11274993704) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466523) (lf 1098969578946330662) (lf 1466523) (lf 1466523)) (lf 7449927719) (lf 3506557)) (node (node (lf 1400995) (lf 139650191573046) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 1130537660848177232) (lf 46734412128261) (lf 46734412128261)) (lf 69826975162423) (lf 94564442988588))) (node (node (node (lf 11074117765) (lf 819734301850910736) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 1062934733606715404) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712332) (lf 12348489776) (lf 1712332) (lf 1712332)) (lf 3391773)) (node (node (lf 112710479126669) (lf 7527046288075924013086) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 12348489755) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818512) (lf 140749836845104) (lf 193520556818512) (lf 193520556818512)) (lf 3473749)) (node (node (lf 10256777044238822162438) (lf 105564659515436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499741) (lf 138004682096688) (lf 499741) (lf 499741)) (lf 1621353597059760200) (lf 79170474893328)) (node (node (lf 8412526040113757855906) (lf 13690896460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457193447558) (lf 1130538762373087342) (lf 126457193447558) (lf 126457193447558)) (lf 2023657) (lf 100061195821110))) (node (node (node (lf 11208302727) (lf 9664364560) (lf 11208302727) (lf 11208302727)) (node (lf 130853293572238) (lf 1130504671069667342) (lf 130853293572238) (lf 130853293572238)) (node (lf 52232641372183) (lf 114362363281476) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 9731956875) (lf 9371810767442782191646) (lf 9731956875) (lf 9731956875)) (node (lf 12416639157) (lf 16375513115) (lf 12416639157) (lf 12416639157)) (lf 1925315) (lf 3514795)) (node (node (lf 1269787) (lf 819754093865517108) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 1130512371275055172) (lf 17114341567) (lf 17114341567)) (lf 7315742765) (lf 107212987498526)) (node (node (lf 8486322021408760414342) (lf 698134917183275016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772262603) (lf 91268860657676) (lf 15772262603) (lf 15772262603)) (lf 7852630077) (lf 139651063988296)))) (node (node (node (node (lf 1138821) (lf 6198808649475800924176) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 1130531058946473992) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 140747420860436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3195139)) (node (node (lf 92918464454789) (lf 6715425576528734748700) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 1130512368053829652) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 17181802604) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 114908697059465) (lf 98967321215016) (lf 114908697059465) (lf 114908697059465)) (node (lf 516123) (lf 828753601303609382) (lf 516123) (lf 516123)) (lf 15906676933) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 864791189650931766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441906360) (lf 1071965573368102982) (lf 140750441906360) (lf 140750441906360)) (lf 16577880243) (lf 810742501865848876))) (node (node (node (lf 4630585349) (lf 774698305577123856) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 747682759690207244) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879407054862) (lf 129753378816036) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 3178765)) (node (node (lf 42334217805837) (lf 85768350122012) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 1130512368188047382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338079) (lf 8707908128071660404772) (lf 6510338079) (lf 6510338079)) (lf 3375437)) (node (node (lf 10182981059645083369476) (lf 7084360466799689891884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056347) (lf 101165472088112) (lf 2056347) (lf 2056347)) (lf 16040927463) (lf 3408255)) (node (node (lf 88255274414894044227608610) (lf 112163071557696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 1130533264412213352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 17114783975) (lf 864790088998453300))) (node (node (node (lf 13221798021) (lf 9371765723749927010320) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1098963530625744908) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027423888) (lf 15570108464) (lf 14027423888) (lf 14027423888)) (lf 3408159)) (node (node (lf 112711552835717) (lf 810734799177547806) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 13154607172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 140753863868464) (lf 876647) (lf 876647)) (lf 3424599)) (node (node (lf 12282224791) (lf 11543314476) (lf 12282224791) (lf 12282224791)) (node (lf 12685058221) (lf 1130511270958104632) (lf 12685058221) (lf 12685058221)) (lf 1621353597059530792) (lf 10939924496)) (node (node (lf 1368103) (lf 13690994764) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9127198728) (lf 57729259987013) (lf 57729259987013)) (lf 2007273) (lf 13087719478))) (node (node (node (lf 13355835527) (lf 1143993478645809168) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605737) (lf 1130512367651176462) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 17181474884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457325)) (node (node (lf 10671480971) (lf 918821191845249054) (lf 10671480971) (lf 10671480971)) (node (lf 12416639145) (lf 2097307) (lf 12416639145) (lf 12416639145)) (lf 8929278100447367282850) (lf 3228003)) (node (node (lf 1302683) (lf 7527136372163099492404) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 1130531062973005892) (lf 1564831) (lf 1564831)) (lf 130307497500845) (lf 86867861594142)) (node (node (lf 22542605918217) (lf 1130485978969063432) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 114358605185036) (lf 44535388921925) (lf 44535388921925)) (lf 1711431637323710524) (lf 10939449428)))) (node (node (node (node (lf 1138823) (lf 9371648630159615164432) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 1130534357481406472) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 135249997512726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3318163)) (node (node (lf 1006739467) (lf 98966515908636) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 1130533258775068692) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321693) (lf 17181884534) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 114358941237388) (lf 9371765736944066543656) (lf 114358941237388) (lf 114358941237388)) (node (lf 1548459) (lf 891803996086911014) (lf 1548459) (lf 1548459)) (lf 15369543845) (lf 3449251)) (node (node (lf 999903581552459918) (lf 918834385179476022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 1130538759688732742) (lf 680003) (lf 680003)) (lf 7852433461) (lf 864785690951942188))) (node (node (node (lf 2483200005) (lf 94567664025616) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 1130504670935449612) (lf 11611234443) (lf 11611234443)) (node (lf 5436448785) (lf 101166210285606) (lf 5436448785) (lf 5436448785)) (lf 3162383)) (node (node (lf 112709673787531) (lf 139648446742556) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 1130534358420930582) (lf 31339772698647) (lf 31339772698647)) (node (lf 1040479) (lf 1107976775717486630) (lf 1040479) (lf 1040479)) (lf 3490125)) (node (node (lf 12147990677) (lf 810742496698466348) (lf 12147990677) (lf 12147990677)) (node (lf 4362575917) (lf 108862053597232) (lf 4362575917) (lf 4362575917)) (lf 16577847527) (lf 878288798419763216)) (node (node (lf 95119098552453) (lf 12885606464) (lf 95119098552453) (lf 95119098552453)) (node (lf 125357547602052) (lf 1130538761970434152) (lf 125357547602052) (lf 125357547602052)) (lf 140204310323383) (lf 98966986031156))) (node (node (node (lf 2617319431) (lf 918813493921644560) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 698140415144149006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 46734814781461) (lf 2097200) (lf 46734814781461) (lf 46734814781461)) (lf 3178789)) (node (node (lf 7527046280383705464964) (lf 7084369466302363254814) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953558581) (lf 13959913552) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 1153035866164822072) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 10134659209) (lf 94563772039212) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 1044936279022436408) (lf 4362592287) (lf 4362592287)) (lf 7449976939) (lf 107212853379100)) (node (node (lf 88859811120682653817520134) (lf 139646433149012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 127552476479496) (lf 57729259986953) (lf 57729259986953)) (lf 17248886969) (lf 12885426211))) (node (node (node (lf 7305658333200028598407) (lf 711654508668895260) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369121227708629008) (lf 1130533258372415502) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1827037) (lf 135253218738246) (lf 1827037) (lf 1827037)) (lf 3309873)) (node (node (lf 9346855575561) (lf 86867861749790) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526453) (lf 137999715532836) (lf 12953526453) (lf 12953526453)) (lf 7047258181) (lf 3178857)) (node (node (lf 10478164998020038606868) (lf 1144013269854912564) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806208975238779568176) (lf 1130534361507938372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 130307833036972) (lf 774711505823563816)) (node (node (lf 57727649128487) (lf 747682759421771784) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 9002749775282748817420) (lf 44535388872717) (lf 44535388872717)) (lf 1720444884563640414) (lf 1597524)))) (node (node (node (node (lf 1335435) (lf 7526983229984559317008) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 698136016963354636) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747471) (lf 140747555078166) (lf 7449747471) (lf 7449747471)) (lf 3482023)) (node (node (lf 13624254603) (lf 864776895999770652) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 16845553686) (lf 101716973625493) (lf 101716973625493)) (node (lf 761933) (lf 1153012775078117412) (lf 761933) (lf 761933)) (lf 3227973)) (node (node (lf 10134659219) (lf 11274879016) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 1130531060959739942) (lf 1564843) (lf 1564843)) (lf 7047274567) (lf 3391869)) (node (node (lf 352291) (lf 12214501430) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1130531063778312272) (lf 1728707) (lf 1728707)) (lf 134706416615604) (lf 918828892922937388))) (node (node (node (lf 10000343173) (lf 810727103401459728) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1130512367516958732) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 127554489745446) (lf 53331750395977) (lf 53331750395977)) (lf 3277077)) (node (node (lf 86321394720901) (lf 756691604588527646) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633159703) (lf 11141341222) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348688) (lf 936849882931986480) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457359)) (node (node (lf 1237015) (lf 819749696624312364) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 138004279394352) (lf 4094074909) (lf 4094074909)) (lf 16577781927) (lf 89619861930000)) (node (node (lf 125905424130181) (lf 13690830920) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839052807) (lf 1130537662727225452) (lf 5839052807) (lf 5839052807)) (lf 2023669) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 918813494458548240) (lf 2617434119) (lf 2617434119)) (node (lf 16040419471) (lf 747682759824424974) (lf 16040419471) (lf 16040419471)) (node (lf 12544200348022960848916) (lf 129754720993336) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3309861)) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (node (lf 1405154423445291048) (lf 15838961772) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1925351) (lf 8560226107782356140102) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 1220745) (lf 11543429164) (lf 1220745) (lf 1220745)) (node (lf 8523341855) (lf 1130537659237564472) (lf 8523341855) (lf 8523341855)) (lf 15906726091) (lf 13087506460)) (node (node (lf 15503532199) (lf 139646433230934) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874249) (lf 7674737322161552801800) (lf 57729796874249) (lf 57729796874249)) (lf 2089211) (lf 13086916680))) (node (node (node (lf 9740205138888510980100) (lf 6346436651858344083484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 1107970730014720014) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827027) (lf 130855843250256) (lf 1827027) (lf 1827027)) (lf 3424565)) (node (node (lf 44533509398543) (lf 139648580960286) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515701) (lf 1130512369127571492) (lf 1515701) (lf 1515701)) (lf 7315693605) (lf 3342697)) (node (node (lf 846763051944411276) (lf 9371864822732938641460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047669808) (lf 1130538759554515012) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8523735143) (lf 864783498371137576)) (node (node (lf 31339370061861) (lf 828747552714588168) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 135249460641806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445881521099734106302) (lf 139651063988310))))) (node (node (node (node (node (lf 548883) (lf 139646433230915) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 1130512367248523272) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 127553281785876) (lf 130306155323533) (lf 130306155323533)) (lf 17249059008)) (node (node (lf 9731907719) (lf 6641602571436743295004) (lf 9731907719) (lf 9731907719)) (node (lf 16308953267) (lf 882790749048438804) (lf 16308953267) (lf 16308953267)) (node (lf 2056395) (lf 17181769832) (lf 2056395) (lf 2056395)) (lf 3359035)) (node (node (lf 10035389090457605734408) (lf 774711501327269928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 516157) (lf 1107975678689460260) (lf 516157) (lf 516157)) (lf 15638241477) (lf 3342701)) (node (node (lf 10551960965571011592206) (lf 12080300084) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 1130531063107223622) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990771) (lf 11275624488))) (node (node (node (lf 872488965) (lf 756683907872915472) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 10403020812) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375923727) (lf 108862657576996) (lf 6375923727) (lf 6375923727)) (lf 3227913)) (node (node (lf 42333143965709) (lf 85767679016988) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 137998776008726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338135) (lf 140748494602276) (lf 6510338135) (lf 6510338135)) (lf 3211591)) (node (node (lf 46732801122323) (lf 11275075624) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056371) (lf 1130537658029604902) (lf 2056371) (lf 2056371)) (lf 7986798663) (lf 3539325)) (node (node (lf 1466531) (lf 12885491776) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 1107999867945271376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 69826975031351) (lf 11544059948))) (node (node (node (lf 13221601413) (lf 819734302656217104) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1130533258238197772) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027423888) (lf 13153894448) (lf 14027423888) (lf 14027423888)) (lf 3490077)) (node (node (lf 112711552868493) (lf 774706002963824670) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 12349300792) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556802128) (lf 140750642249776) (lf 193520556802128) (lf 193520556802128)) (lf 3539285)) (node (node (lf 10671546515) (lf 918828887084433452) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 138005084799024) (lf 12953559221) (lf 12953559221)) (lf 1621353597059760168) (lf 79171280199696)) (node (node (lf 8412490009117514285188) (lf 1144026463994544204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 140754334679156) (lf 126457193447558) (lf 126457193447558)) (lf 2023609) (lf 100066497658934))) (node (node (node (lf 13355786375) (lf 1143993478645710864) (lf 13355786375) (lf 13355786375)) (node (lf 130854635782286) (lf 882790748645785614) (lf 130854635782286) (lf 130854635782286)) (node (lf 65426780905495) (lf 127556503011396) (lf 65426780905495) (lf 65426780905495)) (lf 3309863)) (node (node (lf 87420906365063) (lf 10603790366) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639157) (lf 16509747227) (lf 12416639157) (lf 12416639157)) (lf 1925283) (lf 3539297)) (node (node (lf 237595) (lf 100067638165556) (lf 237595) (lf 237595)) (node (lf 1564855) (lf 936856485035114564) (lf 1564855) (lf 1564855)) (lf 7315497005) (lf 918821190502998046)) (node (node (lf 1384489) (lf 1130480481410842632) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 9395634188) (lf 13758980235) (lf 13758980235)) (lf 208914994790460) (lf 112155823800387)))) (node (node (node (node (lf 1204357) (lf 6641530507245635469328) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 1062934733338279944) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 107762206408726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3219847)) (node (node (lf 11342520453) (lf 7084360458003596869660) (lf 11342520453) (lf 11342520453)) (node (lf 31339638579221) (lf 936833944576983060) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321749) (lf 135255903092846) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 114908697043081) (lf 819747495990444072) (lf 114908697043081) (lf 114908697043081)) (node (lf 11584834534455200006170) (lf 1130504672680280102) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15906676901) (lf 3277173)) (node (node (lf 855771350710796430) (lf 864791189785149494) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1130534361642156102) (lf 565315) (lf 565315)) (lf 9224480056519836713138) (lf 810742495423397932))) (node (node (node (lf 1409392645) (lf 7527046280379342618640) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962452104) (lf 1130494775330652172) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 135250937036836) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 10469687324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 1044920335768289302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778327) (lf 1153049058962374692) (lf 778327) (lf 778327)) (lf 3391821)) (node (node (lf 10537312403) (lf 810742495758942252) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150015983770) (lf 138001057775664) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577798375) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 9371864829330008408128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358017388738) (lf 1071984265065775208) (lf 125358017388738) (lf 125358017388738)) (lf 17114783927) (lf 107214463893556))) (node (node (node (lf 1105927) (lf 864770298930003984) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1130537656284774412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 15838576688) (lf 5839167571) (lf 5839167571)) (lf 3473695)) (node (node (lf 112711552966797) (lf 7527082316872943042590) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 16845930564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942183) (lf 140753998102576) (lf 942183) (lf 942183)) (lf 3473751)) (node (node (lf 12282159239) (lf 918828887621337132) (lf 12282159239) (lf 12282159239)) (node (lf 12685058205) (lf 891813891691561016) (lf 12685058205) (lf 12685058205)) (lf 1621353596925313064) (lf 13087408144)) (node (node (lf 10846928731713944436742) (lf 139651667968076) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 40136939708425) (lf 101164197019656) (lf 40136939708425) (lf 40136939708425)) (lf 16443580601) (lf 107215269199936))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (node (lf 26941055115281) (lf 936833944174329870) (lf 26941055115281) (lf 26941055115281)) (node (lf 778333) (lf 114362497499206) (lf 778333) (lf 778333)) (lf 3178801)) (node (node (lf 10671480967) (lf 112160789856286) (lf 10671480967) (lf 10671480967)) (node (lf 12416639145) (lf 2097403) (lf 12416639145) (lf 12416639145)) (lf 1876069) (lf 3260771)) (node (node (lf 1269907) (lf 105565196386356) (lf 1269907) (lf 1269907)) (node (lf 2089151) (lf 1062957274601717828) (lf 2089151) (lf 2089151)) (lf 130307833233612) (lf 10603487262)) (node (node (lf 57727112241189) (lf 10402988040) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 127552744914956) (lf 42336231399437) (lf 42336231399437)) (lf 2089087) (lf 10939531348)))) (node (node (node (node (lf 1335431) (lf 6641539514444890226704) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 1130537656016338952) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436432455) (lf 747680004737122326) (lf 5436432455) (lf 5436432455)) (lf 3350935)) (node (node (lf 2885787659) (lf 9371756723147742019612) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 1098963531162615828) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820749) (lf 747687701318516772) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 114358941237384) (lf 105564391079976) (lf 114358941237384) (lf 114358941237384)) (node (lf 1548443) (lf 1130512369261789222) (lf 1548443) (lf 1548443)) (lf 1892455) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 918834385984782390) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 140750777180230) (lf 1614019) (lf 1614019)) (lf 13724904574675183108148) (lf 94568939323436))) (node (node (node (lf 4630683653) (lf 6715425569931664982032) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 882790748511567884) (lf 15772000427) (lf 15772000427)) (node (lf 6510223433) (lf 107763280150566) (lf 6510223433) (lf 6510223433)) (lf 3408145)) (node (node (lf 95118293049483) (lf 6346436652957855711262) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 1130538756467507222) (lf 65424767508519) (lf 65424767508519)) (node (lf 778271) (lf 140748628820006) (lf 778271) (lf 778271)) (lf 3539277)) (node (node (lf 12147925125) (lf 98967589650476) (lf 12147925125) (lf 12147925125)) (node (lf 4362575901) (lf 138001997414448) (lf 4362575901) (lf 4362575901)) (lf 16040911047) (lf 774698305241579536)) (node (node (lf 125905692598437) (lf 12885688384) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 140754334580840) (lf 1630279) (lf 1630279)) (lf 1144050111280365750) (lf 98962489499700))) (node (node (node (lf 4764803079) (lf 79171280240656) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 1130485979371716622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135158293) (lf 107764488110136) (lf 64327135158293) (lf 64327135158293)) (lf 3195173)) (node (node (lf 7527046286980976582794) (lf 819741999237611550) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772813353) (lf 16846028880) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 8707908139066776682552) (lf 1925349) (lf 1925349)) (lf 3440987)) (node (node (lf 1237141) (lf 11543412780) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 1130531062167699512) (lf 8523358271) (lf 8523358271)) (lf 7315742795) (lf 107212853395484)) (node (node (lf 10847144912192639614982) (lf 786516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 135249057988616) (lf 57729796874309) (lf 57729796874309)) (lf 2105529) (lf 12886237248))) (node (node (node (lf 1122313) (lf 711654509474201628) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414416) (lf 1071941932995690510) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1810635) (lf 17181491270) (lf 1810635) (lf 1810635)) (lf 3326257)) (node (node (lf 26939175854093) (lf 10603905054) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526453) (lf 828752501791981604) (lf 12953526453) (lf 12953526453)) (lf 7047258149) (lf 3211625)) (node (node (lf 10478164998020038606860) (lf 918833285667848244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568176) (lf 1098986071620747332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1067481769849749676) (lf 878296496611885096)) (node (node (lf 31338833174537) (lf 1130494775062216712) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 1098955282677366796) (lf 59928820162573) (lf 59928820162573)) (lf 1720444884563509310) (lf 139646433132611)))) (node (node (node (node (lf 1597579) (lf 711647911599128592) (lf 1597579) (lf 1597579)) (node (lf 128105521160357) (lf 1130481581190922252) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449698375) (lf 91270471270436) (lf 7449698375) (lf 7449698375)) (lf 3514795)) (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 738675561106538518) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 828752495148138532) (lf 6241755165) (lf 6241755165)) (lf 3260741)) (node (node (lf 12013723795) (lf 1144006672785145896) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 1062940781927301158) (lf 1564827) (lf 1564827)) (lf 7047274535) (lf 3416479)) (node (node (lf 417827) (lf 100062001283126) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1130533262801600592) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 918841537910636588))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 936833944040112140) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 129753513033766) (lf 44535388905489) (lf 44535388905489)) (lf 3211543)) (node (node (lf 95117487743109) (lf 756691605259616286) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 16845684774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348688) (lf 1044936275599491120) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375445)) (node (node (lf 47830836371475) (lf 100067101294636) (lf 47830836371475) (lf 47830836371475)) (node (lf 499765) (lf 129752774836272) (lf 499765) (lf 499765)) (lf 15503777959) (lf 107212047974416)) (node (node (lf 99517413499013) (lf 704584) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 140754334613612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577896633) (lf 13087703092))) (node (node (node (lf 4764917767) (lf 918813495263854608) (lf 4764917767) (lf 4764917767)) (node (lf 16040386703) (lf 1130494775464869902) (lf 16040386703) (lf 16040386703)) (node (lf 12544308438262509879316) (lf 135252279214136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326245)) (node (node (lf 2080514063) (lf 9371765731446508404766) (lf 2080514063) (lf 2080514063)) (node (lf 1405158271937314856) (lf 16846258284) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 1990887) (lf 3408225)) (node (node (lf 1515669) (lf 11543511084) (lf 1515669) (lf 1515669)) (node (lf 12953575607) (lf 1130538758749208632) (lf 12953575607) (lf 12953575607)) (lf 9224444023324234301610) (lf 1144021518205829148)) (node (node (lf 100616656707719) (lf 17046683734) (lf 100616656707719) (lf 100616656707719)) (node (lf 630859) (lf 8560226073697495678984) (lf 630859) (lf 630859)) (lf 2056435) (lf 13086933064))) (node (node (node (lf 79791760605864921497911300) (lf 756690504137375772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282405043) (lf 1130538755930636302) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 135253889826896) (lf 1827019) (lf 1827019)) (lf 3424567)) (node (node (lf 26939175837705) (lf 6641602578033813061672) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953526441) (lf 1044925283906158628) (lf 12953526441) (lf 12953526441)) (lf 7852564549) (lf 3178861)) (node (node (lf 990878240020267148) (lf 98961818550324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187618913452080) (lf 140750642962500) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1648386740300103782) (lf 107213658587176)) (node (node (lf 26940786647049) (lf 1130504670667014152) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 7674737325460087685134) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9445881521099733975230) (lf 786467))))))
set_option maxRecDepth 524288 in
private def p21575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe761ce8452838706840e1419182da06420cbc16d032d063e0b6818e99ef0d1467b43b3872e0eca1d7c397075d35560378d5481af177406b4d47872e351a6f2c4050765375e191831d0595096e0a3802283ab147c0cd8dd703a9095e12b831504b5378e0fa8d709bc3019c6efc5371a750b461cc82d09b6314346d84d0386ce340a6eec5390b09376e0328217058919a634586689bb3082c2a44db983f236e26cec1f50a9935c60cd8d708d4336743504d5d89563572320c1f90c8114a60fc85291baf35bc2a54dd58b860e2a162c1a30589374e36f86c18e3e1b026e8c0711a6d0eae1c783aa9b9f066c0ea4db98336147c6dc40f581ea01fa697c1a31a5d074e0cd81d29a5f0b0c6974dcd8a3e36f26e5c4f50a3215226e4c0ff00fd371e2798d92858b14f41624dc59a3e364a37ec62b0dfa15226e1cd7500f5370629685529b7f0a546df47018e321c022cbc4ff08b2165a6dfc1f701fb0adc07e85288c6b1c5c31a4db7849613ec1fc8db68cc3198413a4da98a0e36a2343c72b0d0e0c3a6dec19b03e6074a6ddc2b51b4d19be0d18d2e876b0e5c1da46618cde19826dcc2b503a936c61cb8db08a53066c2944db78aaa15a26dac4e109c6008a6d9c391057a18a46d38da19b421aa26d8c04708120eca6c1c5a909d91bae38c86eb09a507960d181e48c2b185435045298a52360a042c55b0ae5020e041800101090b1616281e49b5f0e3c01683aa9b5b08f42b94da9872e36a26d5c6450c991c4e11d832e8d371c4c34d4da980960ed26d3c19b0a5607526aac5331aa935de0cd82b51aee020a6d2c6f50a91368e1b884bb0325190615a829501fa19026d0c6db0ccd367e3548d9d8a8a1b6c37d4d9b80e634da288c58b0a2213b238ec5110e3933ce1cb8cf28c53149c23383be878f364c02b86fb01020c6e36d862885a314ec03383c6859f0b3c18d82d09b3300ec0848d8c8d03066434046418336147c02e81d487830e641e043c58e161902157c06d07890aae1578313055534be0398d2e9b2f0ce41a1892c9b2b005406a4c2b9b2a365c615820318b5365e103820f184536565ea8bcf040a2f22336cc9318620a5c6054579834201140e1457586aa12b46b044d78af2135c2ba424f893a02a46b38567049e1c8c386866c9b2714742a54d9186ce0b226c7c4eb00451bf634586fc835f0664018824d035d363604d80d49a7b0d8469e471586020e2a15fc2bf0cff1cbc38a867e830705ac0c14d8b8136034a6c4c17102d6034a6c3c09b01e136160d282350045360e15b81d49b030d841c14d7f872201841df470f8e161c3a6bec27f065d35ee18b832904a535e60d1853909d935de0ea8d758dd2188a6b9c07f0caf195c389c7190c491be637c86738e2619ca6b8c54903a635be37486f48cdf1c5c3374d6d88b635ae39086c38e2a1b0a38ec39700820ed230cc71d0c321b7c26043a9871e0ea2352c7170d4935a615b890e97db06640d74be1871e13d41eb83a88d030a4427b8035036103f616e86610e2e1a0206dc0db020203dc5fc40db97c203f45f640d789760dc4300400d81ae003406d4cf586d233d26b0cd610981359e1a185670bd5359619c8493094e358e2618d6186f6357e37186e50d25064e0b68192832b11ec23a8194871b068401f8513053e08740e4438b871a0c441c5460f80960ec2306c0090c1e18321e4c071079135762618d5b8bf2356639486dc87930e6429d83c89aaf142410a85529aab068c161821903c9354e27b81ae9aa314642a64d4f9a7e1a0a301c5dd0c0535366a680ff00ae31226a6c04f0785352e1cb81a1009a008a388cd490a951c2638b87088c2b18543884a7994f229dc2454d499a7e1bda6a3c515009a0eca6a2c6db0d4134fe38c86568cbf14c469d46178c2e197a04fc171013d0f0e1cc83c28ca714fc13146218ca6130c31086e68c9734fc3254d438af6099a6a0c6dd098534fe39586dc9a7b08cc1334d3b87320f2269ccd2b098534de1cc853f079134a60b58d289a6b0d2c1c44d338d3a18c638986309a4f05ac69346b98e561ae234fc12d0d3e18f6385863c8e071c4c3814d318e321a6a697c53f03c934b636e86c98e561b2235ec6450dbd187630e86bc9a5733b436f46d18d921cac38d46cd8dca1b4230dc61b0d9934a62518d278696060a692c6a10db61972691c3491a1918de25186368bfb17742fe4d218a96347e34d87190ded34760b6817101e1346e2ad85708cfb19f438a87209a3308cc131456d846615b40db82549a2f187c3924d15814215846864d1386920e0a688c2ff07050bd617a8ce29a1f06940d3832e9a1b08cc12c4d0b8cc21c5c34c4d0999fa0de2683c68f0c8b1c7c3224d0583660d34129473f81de065239ec73f0e7a008a236c44f08d9340e13f8d0184660d341974cff82ce12840ba4cfd99da1a3a67dc34f19f304d40c04cf7894217a267ac16d029a064a679c511076933c632a86e98e2e198234ac6210d29182e30586e909a533be0b6819499db1c7c38e4ceb8d1a33a6395864a99cf1cc4328c6e50ca11ca6395872899cb028412c42f385e6338e1a383828c8f1ca4395868c8c6f05ac06783510305187e30f864686ff0414322871f0c6d0df625484c2830305ac0c0430786fe0c1c1be4ce182ce125419b8174898f05a4256835503111316263846f0989337e2af83290915) (ReplayFast.packedGroup 6 0x10ec25484951dbf3b6435e84c28c771314082863b0dcd3b760c58edb8c96130276cc341014a05da66dc4ab095a23925efccdb17be0f3c66e4e91893a3a44760431d826a0aaa134c1db04490996134831d04c93b261a78ec89acf124469c8d669daf113c33c4ed583b20b3a769c1d91bae098a2afc36f0abd3b4639785f69d9f03140bf4ecd8a26071a75ec0a102f934461b08d108e433af43904ecb86ba12e42fc4ec9826a05f2752c1231d493b1e1b082f49a8703746a14ec585ee0e1a761c0c51a513b062b3849d0bd93afe24e8d668d6f1a5435b42998b2a0a621fec3df07f93af6361845e9d7707846c84eb986ae17da75bc43309793ad619f85950bd13ace0d98281054902ce05f80b300453ac628683b49d5f189403e467f8cfe17da14cc33f053217a2363c6490d8d3ab618183829d57030c0be825904a604cc28781c89d530d1425085610bd53a9e09a82a89d4b16441544ea380d6008a750c30307153a7e35a84bc9c070d7c7014e9799ce062a33ec3491d2d0a6633e82989a7b037469e4e9d8d86116a74dc36104cd3a662d385f69d2f0d841c44179825605e274ac0eb04cd1b3636687309d27167c2fb468b8d161c92748c7230d660ff2747c0c303053a361af82e119c53a2e02481c29d1304f42cf82cc9d0f07641304e858a120712741c5031c553a062848e7f807e071a73ec1fd1c55353e22982931a9d39ee02880f900f538a67148657010539e629581d29cef38ac07f8d729ceb00ac07f8d731ca535360408d4d010535be28f8d6e9ce701fc18d86fb1b2539c60368dde9bcb11646f24e6f805a0f1a736c51f0a9539ae0288e698c461ba420a4e67808a071a732c2b5039d392e28a8e4a9cc70c6c03f4e618a2a013470c42c380de0b0c0f24e5f8092144c15181c89cbb1b2c2344e5b808e0ec272cc02d1caf01fc18d86fb1aed395627b8d929ca713dc7154de980fe0c6c6f44e518a3a0f540158e4f89ee3922726c02d01011c4627b85190e2238aa37ec6fd01eb009c02880f49a5f08446974e4b809a0ed2724c6fd00fd391e27a8e3e9c8b140c1d48bed07d608f46c64e438a0e1bba720c04b19e51bbe02386ee9c7f0eac1d48497089e19ee1fe86b30cf514062808e2a9c7b0a740e444538526114a71dc503075138e629882ae88a714040d843e587ca114a71bc27f059938d60d88d4f9a9e0b72292c52503a538ce03f8e319aea074a717c3d10a9138b61fa89189a4334841d44e2b8062091c5f64e29806e0a440d84e2784fe0d9c16646f984ea1be42a64e2589aa34ea711c4d5038d38861a68d0c9c3f14240e34e1d8d46185c0d84e1b8e221b5a70cc1e50392340c0e34e178a2a072270ac515038d384e01f81c29c2313dc3884e0f9a7e1bdc2a34e0d8082024a705c135069e128c0c04d6f89ee152a23bc51f1add105628f81fb03a5103e20784770829382629580611c0f1ba40e94dc589ea37146504e058dee34c421a8be09c070ba41c14e0187d615ba6ffc4c11bfb19ac36f4dfb84fe0a926fcc23b09d90fb61f686789bef0d8c1c44d3389f60254019824b015e34cc1d44df587e62f826cfc4f11b3d37ce18a81829be313c42a24db980ba36e26f7c6f70a8935be6b78d9c9bdb34c437b854c9bd70dc425d8cee9bd31bec2a64ca1806632826f2c4ff0755378e0208507076532a61a5818099330a14090472b8e5632a464c81f5193d26ee251817e8a9f11644dd454d8a9e13242a64dd98dea15121e1c0670785373610d85330aa536fe25d81969b7b0f9c04f4afd95f62bf42454dbb8c26199a6d9c5050aa535be6b78d769b4335dc27a80370dee34c41d54d9d80b6147c0e94d7789ea15226a9c6f50a8d337e6d08da6851f0904147830e99430fd45f04c9b8a1a0eca64bc0b100451cfe1fa803309ea34845f0472b8e5632840f88c9a8e5707e41058c968e3f13d46c9463d8c7a002238cc49509810f1e1ea83c68e2f07dc6bb470d8a3e378a385c4f11bb11bce28f8d9c8a53147c294424f8686093a378c5e119bd1bbe1cb8de48ddb01446e646e580aa36fa371c0551b7914461cb85108db701846d94629872218a236cc0611b751b5e0cc8d5282eb059c0ba418b82d2062a0d6c199035906c60cc81b082ef059c0bb417982ce05e21d3c38f074d0eb61c783ac831b05a40c6418982d206220c3c169030d075e0cd81d6839f066c0e743bf87220efa0e8c19b03a11a5e1b6873e8c931a5c324463b8d2e18ea35ac6e50dc51a2e37286b484631a2c11846778d1619da315c68b0c55184e36d86128d531b6c35446338db618ca359c70d0d6518e638686388cd71c7c335430f8e3e0c3a357c71f0d5d19e639586788c231c2c308427d8e3209f2317c7190c5d182638b860889a71bcc26946d58de2134a369c6ef09a51a2637684d288e71b5c239467b8db211ca33cc6d308e519ae36a8472861f1a24187427d8cf209f2308c67b04f908c633582308013184400446098c120022309c6130011369e0308da6855f0e6415741af89fa06ba340c2050d01183e1cb860e9a270d846894de780e20f0a6abc0711a7518062998d56824305bc090458f8bbe163a2ffc5dd0bfd157e2ee860087d30e6c1f4417d82d605f20bfc16b02fd06160b58184839706840e541c9834207220e2c1a10389071e0d081c687630e5c1d844538bc2157a145c1a70515)) (q (ReplayFast.packedGroup 6 0x1dc1f58111088d0e7e300839e88230fe4699439f8bb22bda13bc31706520964244847b0822044c61483f7105d02661f7801100260c5c19482590912120418f847b064a121437882630cea079c13b81ff041a082422a8099160a2ebc1cf8b5888ab0c942428a2b148228cc1cfc5090a660b14233409988f612241f78481090a1bc4194831f04c619d40f3827703fe0834104839f0826099c012801100260c5c12c80ff08aa2b6404c83f91c722d8a04cc24b105e02642ec8b4a8133092c0b688c502d622240b284fb1b6e1c1438386331a8a19dc04c83ac88ab11545b584fb1b6e0fe41e785878e0a35141d444558a460e4412585550a66115457b8b4b0a1213ec6db83f909da1bfc3cd85870c1511562998325090a355416284550a12119e27681c50b1d115657c8a9f160e0fe42338950873f00440098325090a013457f845515ed09de33a81e706520c7c131847b0902122424286f107de0044009832516de09dc1cf8b89040207f450589fd08ab14cc28382c509da173c2c7427796de27941258317065209641f7831f04ce2b84012848902ca05ac23d817102da104c50084fb1b6e0fe43828707111223143198d450cee0eb407880998936037407980af04ee02641aa8337096e062c32686450cd611540ba4b6f862e0ca412c83ef063e099c244847b008200fc2098b0316de043477e895296df05c40b68329063e03c41334a4588b20a5c499467586520c7c13383ef062e09640b8816d0cea2dbc0128a4517562794020803f146e2c0c51584fb04ea2fb469f86709757092c13a86710e0234fc6db81af17132e24026804113e52e26500803f15f12916244847b1492284c125804108262dcc1fc8903011a20ba33ac329063e098c13383ef004a19d45818a4509fa2fb432c867304ea0ca418f8ef104cd19d6194831f04c6099c1f7831704b212240b7847b02e205b46a584130cea2dbe07980f08ceb01240b8816f1a9600945b78bab17722e2412582750cea3bbe18d807a971328dc1e78b88977305c40b78d4b00fe18943138d310ce609d41258a37144213ec6f28a4d1dde17345204bab94922dcc12583f9120608545d783db0df12dbe0b8816f1a96015c5c48b6f167e2e325c4cb3f14752dbe12582750ce21c046db8b63167f14fc1574a45804a1224240847b090a2c0c51580ff148a09d433a831b00f6015c1578afc948b145c29f853315f62bfc02b84f107aa3922507c0f704e91e761fc890287df0c5c194825902de0c7c0b883ef0f3a06840d48d4b0eee3c040118a0f1dea098a507c39906520c7c5228bb916de2e2413185230066079c1098215141e2eac07f83cf00ae395a3cec3ef062e0ca412c816f063e05c43ce8b0304c6068c77f4b0396063bcc5224b03848e092c581479d87de0c5c1948259091205bc18f847b02e22cfc518879d08260e5c0118f038346098a1f7c31706520964244816f08f605c41f78b3f14623c04579824d0f3a104c1cb80230346138c5848f0303ce34ec0d78b351c121952781c1a31612138c26d877503de154c59d479d95e609340b781710f3a0fe459883970046136c1d94f0194622cfc18b832904b212240b7847b02e206846a587770046104c598839907f22cd43ed83cd079e2cec11089f88eef05bc0b88f0287df0fbc18b832904b21ddc244816f08f605c47808249049628ac0d08d4b0046104c26c81c703ce3c2c77e87ea9e17092c1cc8a3b02e205bc1248a2b1a9628dc5168f0900c214ac58f89e5005a0f3c7834f0986520c7c1304f079a3a03cc7194f059aea01fa781c1c7034213640114f01862e0ca412c816f02e21e9c77fc7a900451e7e1aa83788f3b05bc0b8879d0f3e008a77ecefd07ee0fcc51b4efd947e0fe45b349f59dfa07a40ff89f49dfb2bc40f989f29df73bec10081f515e13bee57f81e9163513362668546963f043468e43ef82de05c452283ef004606845818247163d3be62e485fe963f0c5c19482590f4d0fbe18b832904b21ddc58f8a450af60e5c1cc8b6f171200cc295806107de2c0c123850303d22fb435dce070ca90fbe58f839917120184295839716de00cc26c81c703ce0fbc5d58221141e03fc1e78e3287df079c58f839917120184295839716de00cc1948165063e0f3427a8ef91a8a1aa41d583a919420efc24b83ef089e12bc33586bb085a03741304ef980c214ac33381d28eef05bc0b881a300460e5c1cc84d91df229145b78b8900661ddc58181c703ce084c10a8a0f175603fc1ed8ef780ae147472b477789b214e41238efb17561ddc0f385528eef0e5c5b78503048e00cc1cc8b890eee086c50783cf1ded3bee1cc8b89072e2dbc1e687989df33bd412487a89def015c73b4ef589b20e641cb8ef504961ea277aca37147628ac27d81c703ce084c10a89e51cde2902779c24914553bbe0d1816f02e23bbc0f3820d13ca00fc01184d9038d3bbe0b8816f1a9628dc28c81a31dde008c1cc84d91476071c1e684290426152450e89e50df600b402b831b00fe3bc60798d1c9ddf05c40b78d4b146e009401f89e507b6152437d831b1cc305c40b680831cf603cc0788a1c853f14fc0398e60838b0a7c0e24eed815a05da775c1a503460982774c4ab02ce12543354ee789220ff2367c369029a063a30ec42b0c3a1b3a0a8c36902a2063a772c4951db23b8e35e84c09dc3) (q (ReplayFast.packedGroup 6 0x106c53347db95aa05c40b78d4b091211ec20681a1045200fc0118b59144e05c40b781a1007e008c6a58acd07ea0f2c3ed4b5987322b425aac2530ae52ca65948a3a9697141468d4b2988322922592cb7314ce097c5884af788322dca52ec07f1aea1492500c0551b861492114c22914022b62509c20916a928265908b1508522972502c027005a28da500c5d315d927ce5c88bc1085229ea4f4c9e914662d3c5a58af700ae140c73b49e983fe082457b49e586520c7c13145cf8056009c51543af8a5a161213bc3af079e09dc5c243af96d6174c5bf422980f60ca40b7831702e208a41d785cf0e22352c12984668e23377c38883db07aa27f2388ca05079a28022e7c07b075e156c1148ac1065205bc18b81710ca614346a582530b9e27944f98a09048e00c41008e5307a2196450286311ce227a404c83eb0aed173e11483af07ba0f546ef8b82875f08a40b78171075e173c6a586538ca60f6c1ee8b668ca728241eb8a008b9f0ebc1148ac10ca627944f98a09048e080472981010b9d194e10683dd164a28fc3198c28875f08a4560807b0e22284c1ed83d50ca628dc28683ae8ca7194c54bc20d0912120423d848515fa2e3427b8e530a32383a509c7111582279450989f30a3213dc1008e0f1ca51c46114832902de0c7c0b88d4b0e2228041e68a05141714f4133471182e205bc6a583db07aa2d8c329ca0b0a7b0ca418f8653055d08a6560816f02e227bc10682291a9614f401380ff0e222ca454b805700fe0c6c37d8b58972f372c5b7c42914cd2d665708dcb15992ca63888329063e194c69d4b0780a2014c6ab8a54952f009c0b8816f1a9608345c68b631772372a388c2290e2227bc560853d00f605c40b78d4b13fa13d42ad80ff004e143c1068ddf152e147c58a825f14d603d431286271a6219cc1d4827507d636b24fecddf16c51c464f78ac1045214f407f8027041a015c6f4453d958201ec4fe8b5888cf143429e422988ce2b044f7820d0a8601ec583802701fe2ca4388891d1a6e08a2594c51d00ae2c0c03f831b0df615246bb84ef15f20ebe20183ae960f2b041068a2b09ee00ac5948b0713fb03cc68e89fc96532b041068b6e88cf2b044f7820d00f62c942338b2916b228ac27b802b16df398418d86fb172e1522233cac113de2dbc233848908f605c40b78b6f1a96103403d850f13de2b04592820d1756156c2b9823d1712189c339827515812eae56089ef17562dbe56089ef164a2dbc55d4711841a1224240847b090a2bf473a871100aa014422a8b8c9a9b2d8c5818af888cf009c592820d0a8605bc0b88d4b1a9a2d8c5b3841908362dcc533825f08cd35360138d4d1dee2e0a6a6c02719421a8c3158d4c9a67028c3044bab841a05bc0b88d4b17562dcc6a88bc3804e2ee25d5c027041a2eac5dcc6fb063635325d5cd77172f145c69d4b89804e35325b7c20d0c67091c3194b59841a2ca41cc816f02e206842878d4b004628dc012804914423984312831b1a621bec6f28dcb1aee2934524851b0a3e156c5288a2d0b1635e2594c16f02e228ec583851d00ae352c72c8a36964b040c07f8a3e960f28ac51d8b0380ae394254bc0271aee1bec18d8a4580fe015c5684a0b86520c7c13349fd81f203fc50e495380c21c32462c2011ca514f620180848a6b14f429c8535165114f65e1853d1641222602b83be905f156c6bc47ab89ea13dc598804d15e51e760df82528f3705bc0b884e91b1d1c1628686fd88060eca378c40d0ae519de14982b70f55197e0b781711b6910462d48ef90b1d0fbe59a8419167101ee560807b15b9026604a80f7015d01ee18b832904b20fbc04c807b13de10440208acd08f6122402084130496197a338cad1079a2b6206dc0db055b0234417810115a9036e156803f12063bec12f808b01b620ba156c03f007a17340b58889062e0c9415689310256253a208c02513ca010401f803d146e2c0c5158411148217345108a2b146e0c5c1928a4d055a2912208c4fb04021b5c69f86f71bbe28ec0d7c3cd1b2501ee513809907de009407f807b0ce2015c208867514e2097c58d81f30a56074c7838663079e34fc5b581af009a2bfa33ac05709e208341ea8e728823015c07f80250cea10445b5804d15fe07fc0d78eef0cb9104607f83cf082119d6278820d07aa147437e4671804a377c07f824b170a083433a867104e919d6278848902de120423d848502e234c469f81af15fa352c5b183f907b60ea2233cb6b16220834233465f87f2254a319ce530b9f1964339827488cf015428f8f06838b0f747388b8480f707141f7865f00f51156535825f162901ee0ff84fd1c56197418d80ff004a09dc02b807a84ef174c5cb41c584960fbc18b832904b205bc0b88277038a11546a580490372087c2e6847b0912104c0b58467126222244a7859502562a5a233c3f916962ddc5438295126d115603b839f8bb208920e2c277049601dc18b832904b207144fa8908838b092c1f7831706520964244816f08f605c46a580490a123a14209839f08aa071448481f316222a0459283f908b2253a22ac24b161a2d2c0f9879c873f092c18b832505a6082415489030b920fe45bf427784960c5c1948259073e08244848099042a097c1cf80ff049601dc1f7802514b609dc04a84670c4a18bc22a80ae88cf08240128e7a88ab) (ReplayFast.packedGroup 6 0x2e6c2ad856f07d6100c05782770c5e3aba03ec1f1128e14f40f381ff121201ec035850f0016071c11e822903920a74027808d0cc22cd45308a85146202542148029168601f42ad89f98c4a18bc70080ae83ff07fc59d820715e507fe10681ff15fd08a6114820f041a2cb2114ca13167507c64fc81f113de14cc2ec8a0f04522c22507c1f303ee2cb24fcc1e71b652426022890893eb27d45848af303da27e230ac6150b2d251e0f889ee9213143c12881c68c7b15ac31e8429174107c648481e703e214cc6d941f1957a058456381f1158124260b08ac715b2082c5604905880e3622481cd1d021201ea42ac00b007601ea416c16f02e213942738022839f07cc15a8e7b1aea073a3edc047080a36223cdc10f0f3300ec049477782de05c40d1807300451d0e28180391ae62fb239fc1ed00fd197e32f8d3a8e7b12e40c541c587a6071237ec4f103f61522329c6531cae2d9a378c4a1068a17aa338cceb06f1198659d83d5166918f620e841b171915ae244848108f612145378a79083229aa29ec53d1612083458d453d83e607ec59d422984122c32096c6610a49036e31e812c815b1a1c36e408d80f62b0451380f701fe296403189ee80f701ec11480ad042e036c18b83290a7a094c0da865f036e06843cd808d0ad613b41cc8221055a1f8a29ec07b045202b410b80db158205bc18f81710a7a0684287803f042608840e58023073219c417982ad0f9e09c43cc46718732085c0b781710ce20ab439e467186520c7c08682608a7b01ec11480ad042e2b345608229015a01ec10b80db03ce023451383eb00662aec1238e830cb218c404c8b1f14b1023603d82290a7a02b410b80db011a111a29ec16f02e214f426c84db004514f60b8816f0a7a008c272807b0ce215ca340cb050852296a338c07b045202b410b80db06520c5c129821306520c7c58f82608a7b01ec19483170342139c5aa42178a1a010437e40db815a08a406d8b1f063e3baa06dc6f1062e0ca41148681007e094c10b80db15821cfc5138acd048e231432c8673120219c46ef853d141e296239fc03f15751bc61148681007e085c560820115751a0610b8ac102e205bc011878909b207d4100820b0cbe2aec55e8ac703920b940f242ad8ce22b3210bcad901b708a403d8329062e14142a984dd0cbe00fc1298570815b08a403d848908f602b40d186f1081a1a0406d82170eee2e6a10bc229015a068c37880db16ce1a0429c8ac100f605bc0b8821703ca0ab4287803f0392008c1cc8b83079a1dfc10582e716a50ab606d8ac1015a085c11481a30de22d9c244847b081a0ca418b825316fe30a4100890312020e844824217845202b40d186f101b628fc03d86810ab6122423d840d15820ca40b7831702e2085c109825316fe0ab401184d90ae50ab66148b53062e05ac192803d011a2a3c15282ad0522221c053882a81b708a405681a30de22b040b78171144e036c0f3821b04261cfc1cc808f00451cfe39f8b6b15fe2e141fa8033048e140c5f683cb1a4a0ea239fc489090211ec242882d0e86328439f86a30a3a185c4628afc8e872d8c57c851d1c22231206dc229015a068c37880db0fb61d0c416c3d107ae2d8a3a1c7db015a1a042bd822903461bc40e6874316c6106c592474382e205bc05681a3105a008c560868104be289c080848908f608a4378840d07ea04543a1482d8fb62b0406d807b015a122423d822903461bc420686810eee097c5138329062e00fc129882d19421a8c30b88c514b6106c57d47db9582036c03d80ad091211ec11481a30de210343408777144e0ca40b7831702e20e64011803f04a61f6c4168ca10d46185c4628aba905b00fc42a8af712011f6e1eb885515ee242206dc07b015a122423d822903461bc420686810eee097c5608a27065205bc18b817116d60fd43ed8399004600fc01e825315fe2a4412380da8fb729c420d8b848eef156c282856e8d0308a405681a30de22b040b7816b0fb61ddc0f38217042620b44a38a2b1482292451b8a33007213dc1eb8dcb0dee34fc0d88681051a288401e813a928f2b0411480ad03461bc43ed877703ce084c4168d37128e2ee43cb494789122b0411480ad08f6068c378840d0fb61ddc18b83290426094c0f3882d1a6e251a416ca3f16ce2e845cd8c291d06146427a8e0e8eef2b5411480ad034605bc0b88777007e008c1cc882c8eef2b0411480ad0fb61ddc0d186f106520c5c1298d37091211ec206894695ef2dac1008af8928f2ca457b83f5128e0f2c1eb8b8495ef2bdc5b14bc189b213942b94777847a1ddc5e08b7e8eef00fc3bb4bc1978234dc3cb4bc1876e2ca45dcc24708322c125bfca3f048e30a242acb7f146d20b656a8ad11023106457047db815a14cc114821b1b6601ea056c9e51e1202b47388ad08f2f1224240847b090a28ec1238afc8de305bc0b883970082008a056c6f1062e0ca43ed825315aa08a4560807b091211ec5dc89e51782355420680ad07a20f2c5b540ad9df604040b58797015a02347168acc815b215440880ad10591e5e0b781710f2e008a6aac0411d611e5e3cb824715752f0603d831706521f6c1298b4a97730edc5168a2b177229045a58b28977307a45d5c52b00c20f446b78e070de91bc618b83290fb6094c03d848908f60e5c26c84e50de12dfe1238af896b3)))) (q (q (ReplayFast.packedGroup 6 0xfac0418d3103322d8c2138af902062c0a0d8c04500fa08f40418d3f0dae2aea041c0830c4a0202041c05700aa014422a400d808a010c02380a100fa05ac00680f30362189404141b180fa2b7469f856b150e2be427b81b10ae60a5c2858b768ad734c403e84f50a222a2c57d8e291bca2d3c2e88b908a2301f40b280570a3a01fc311831b0d4a1bec28883be845301f456e816b02e22cd402b822901ea01fc312831b1a6234fc37d84210a6a03643d58d928a6b0fac203840916722f84598442180fa2b7411e82510dae2bca07ac16b02e203d2114c05715ba05ac0b880f30452009401680d308122cc2114c0f300fa2b740b581710452034c48280d107d6102459c823d04a22cc45f08af30d460fbe30b86d6845303cc28e80a100fa05940b58047008a1eac5988af30452003411e86d70caa19743528d45077e0ea41ef84af086a391a114c0471662147403e8add080e2ce47028d7681c301d456e80e101e608a459a8b4300ae0fbc012842087df2d0c48283ee88431474050807d15ba05940b58047008a2cc457984191672101c006823d0dae195432e86a51a8a1082114c0f315ba1224240847b090a03e408182290a6a29e45d089050016347229ac51d00fa2b740b58535084e36240068025008e011411e8af909ee386a29ac51d00ae028403e8165005a372c37b86f51a621a94210c3bf084a107c723422980fa2b740b58b8d1706101c48287db001a00940228b63047a2bec6e58d490dad038603a807d13ca068c2108229171a14640708dcb09931bec18d808281c301f456e816f02e22d8c1cb8047004603840278e4e8453028403e8add02ca05ac0b880570a3a01fc3128623063634c469f86a50df60efc26485350a222dcc11484090dae08f406c4511895e147427a8e2f0a220ea229ac4af0a3a028403e8165008e01145b98b0509ea38ec717851187be38fa264c07d15ba10a420c8dcb1606132402380451a991326213816b02e2071406980d90216119e1288c28884f101c2048b668843068c03e8add02de05ac0b88025005a00ac11480e1085207140358023072e353412880d9080e10645b340e1891205ac240847b090a05c457e80e116c508a60b5817116e6038458241c582d605c453380e114b503d601280f482bf042c68e40f5805a00ac5988af301c3102412880d880eb01f456e807b011a002c027858b00ea01ac07a815f01c228b458a8b21004e106403f8b1906361bec382853c81c301f403d807500d603d456e858b02be0714034804f011a147c1148027146228ec51180e112a61c5c2798a330b7e2932114c07b009e023403e8274838b01ec027808d14822c6c5d7802714b9057e03d800b08ce057c5248b8482bf0f5411440f58b1601ec0058add01ea057c2338a1304522e120afc07500f601ac2c5804f011a01f40af81c514762c5401382759cd201fa0e2c07d011a01ec027858b00ea01ac07a815f0016289c03e802700fe188c18d86e90df6147420a807d15ba1c146bb8b1082bf09d45c240f580ea162c03e80f500f601a4035804f01d2057c5c28b15038a10520afc07b009e02341c8815f04eb290458d80270a5638ca0afc07b009e023403b816b038a10545848a2d1542009c414874b102601fc11686230c4e057c3398a8104ea046469941c580f6013c0468667063601fc0138a2681eb07145cd83d5170503865208a23145a29441ea86da80eb162c0708075170a29ac59a807d14762b7411480f50c461ba46ce8b150c4e19cc287807b00160234213427783b62092114c3dd17060f6c0f88b6280eb2b74070858b00f6013c005808d00fa01d41ea8f090452009c03f86230c4e0c6c35286730df6132413b856b14ee1c145cb4277809e01bc52a862914fa147456e850f003201f42bd855b084235e413b8e2e899301ec0378add0a1e002c046807d083610a42108aa5084f076c0e3823d04e910860278add0a1e005c3148421084e073429a807d15ba2d9c5d08ba70ab614446e38ba2884f073429a800b00322b743828b7316f6156c2c285a91af1108603e871e845314741ea807d15ba059450e82290c4a188c69886a5077e1084213841b147e1c145028e47146d066627a83a880eb01ec027800b011a01f456e8b3b1482009c524807f0c461ba403a8aaf00de2c6c29586e280eb29c4520807b011a03842c58077027a01d456e800b149210a45d7804f0a1e066411e81db038d066656e855b012a009c03e89f900fd03862c5807b009e023403e8add06520c7c0b68d7b0b9e119c03f86250c4634fc3528661072209840f0806f03b6038459d8aff148229c455781991cee091c04a860d099222dc09f83be81c30e44046807b009e01f42e7807f0c4618d4352851d077e1e5c52d8a2b153e0254070813f02821dec3044797811a01f45814661970a2cd43cb86d715f5119e6bd807b0016198423383d51493284c1e98b9a88cf2e1451d83dd07b62e0c5b18467152d284e1ea83cf0e0a2daa507c32904c1251e59d83db1661162e18f807b00da0ca403982608a7b2c6c5908dcb162109de279858b14f508a607a8a2683ff34e42f541f18806351a03ecadd03ce07c44a3853d03fe242403d807303ce07c44a381ff0a1e242403d800b038e08f411481c9053a14f4035804f011a01f41068a91148229c40148095170a143c214841b175e) (ReplayFast.packedGroup 6 0x17da053c49f014d109625584c0882b030c764441186d209fc0a682e507df16bc16643d9894e1c621dfc2d9060d036e04a802f01b50e7e260831f9ab217da13bc3671d0d08a625d83710bfd08660a68369059107561918313036609520e5c26304ce026c75141c5894205da0d8c4a30305029e053817682cb16b46c1415f86e236fa089c04504a2072a07dc5550afd03d6257844f0c3a11aa070c02b09ee0f1a06cc0550829034e01c8503075502fe29b8584811b0ad40ea408385fe089203ec50300720232006c07d001a019c42a865e80f7024c0b08226801b00344f7807b01062b4456a841b12062962041c329063e02fa03dc85515ba0ca418f808300f602fe032806304c102366f282971c39020e087890480fb00344f740178072140c5f6400d95ba020c03e808d001a005c29985050aa6076c03d882d0ade36c420380e0802f2b74006850500ee279429680171696154c05f807a811b0e64041877706520c7c0468e7104c501f6041800d06520c7c03e83990eee38e4130407d80fa2b42046c31f0732020c3bb8a0e80fb003403e8027005202345028da91441023656e807d005600b40468db115f1023656e808300fa00b40b5817104a2034c06c407d80ae020c03e8add02d605c404680fb02261c14203890502160364079823d04a21a043a180f4822703ec04683b7010600344f2863d15ba044c0d180a102de05c40b6806b1b0e008c07983971022015c03e807f0c461a943128d3102ca2e845b38c290a4638ec28183bf07be109471f4113842a242207dc08d15822b74006850500fa156c2b78571080e08f412880fb15ba1024203805700fa044c12f815f0e862d645b3415f820608a2089cadd0812101c1f5805700fa044c0818b19084e39e46858e3a8227015c03f87430c462c443748e7881f7015c614810300fe188c374841b14b6097c73c8af0811b015c03e808d00fe188c374807b001a01dc56e801702be03ec046807b022609dc0d8415f95ba003403d801700ae01f4046807f0c461ba456080830a0a1c140af81b10a66015c03f86010d02189469f83b70aa608644f484530b9a27ca0d8c3b71cf228220afc057011a01fc31186e900f603ee0358ae10a4a2af200bc017003214142ad852d09da1614240831f064a121420840bf8bb20944112408386520c7c04180bf04cd03d65b78b72817f002c03d8d1d017e030426b8adc81070034005807b15ba14142ad808281c303841e783d9170503865b183d316cd020e2b780cd0ae101d61cf8db2801b01dc56e8329063e01d40068db1128e2b641ea83dd07b6109c5b1808300161c445054083873201f456e816b02e21ddc06c8b11047a094428f8af90dc600ac67886d6801b2b6403a807715ba05ac0b8800d0732038407a8025005a00ac0148777084e020c06c847b08cd03d6070800d00ea06c422a80f502be11541cc83b70eee011c4fe40f580ea003407081b108aa0e6403e80f50eee011c0228b3101f603cc07c8d1d14cd03d603a800d01c206c422a807d15ba05bc0b880f51a9611ec6148b39163213dc0e240f5962203d402a8b3114ce03e41f7807e88f71434377445595ba109c03e800b009e01cc0368d8908f603cc382807f162239ac53341b1801a0ca418f81b108aa01b4130447b967211ec58c44558362038403a815f82be2c6402a845482bf0ca418f815f04c1115628f845488f729bc07c8f050dd9115603e8329063e3c1c130442181f201fa1f7c62306361ba437d84150a79071602a870c81eb01dc06e8d1d01ea03cc08585191632015432941b181c2003403a81c5158209d4079853f00e601f407c81b10df60c6c0408d1d160d09d60398dde845303e453741c580fa003403a84c900e603846ef807306520c7c13380dd0363372c07ac489090211ec2428a7902be2e82070c07500fa038400580f50992153207dcaf909ee2dcc28c84c90a9103d60b680f3020603ec6c38a6081c30384006839900ea01f456e816f02e21ddc07a83eb081209d40d8822900fe18943118d310dd214d45f08af916220684376802300da0712114c16f02e2013c02a802303422bc20d8c07501c203d413a800d07321ddc03e8229036109d656e816b02e203cc08180d10842349429a422995ba10241f5807d0c4a0c6c69886fb17c235bc58840f5801a0e643bb80e100ea01f40b5817101b2362411e80f301ea1b5c32e831b036301fc02a8abc81eb36240798add02e205ac06c825107321ddc03e8af100aa09d2070c00d073201d403b807d15ba05ac0b88025005a00ac01480f50eee040c041840901b208f437c408395f22a1c287890904a2072c14e822c801b01d456e80e104520034012802d0056020c069c4091599020e0b5817101b2094464d8af8801b01f456e816b02e2003404181b101e6034c48280d10a2208f412886a307de30a20d8c083001a01f456e81b100ae01fc3128d3108aa14461f58199084d115603e805700fe189469f8d3115ba02840b5817101b208f412886d70a2230a43828af8836301f456e816b02e22e0c203890502160364535823d04a2014457d807f0cae1b5a041c00d00fa040c04186251489020e08180a100fa2b74244816b090211ec24281711a6234fc0418acd17c20fac06c823d04a21b5c2888afc81072b7428684090765003656e855b00fa011c02281b1001a)) (q (ReplayFast.packedGroup 6 0xd6c25c84850576062236dc5df0db528060218045055527fe13382610a7207924fec33506f527e64f98e6705490ff625c835d19d21ca41fe49f3854a144c154490786ae0dea43bc205196517b632485ec8b6b16d45e78c3503f6316a416c15302c520466838378820b0d64082480180f226da3e3c14f1d7510e61a681bf08711d0e27084e50b090e1e1b18386889b167c09e844c8e3f11fc05b809e814f0d140534717868a33fa382cc43056e31822c1c5830e0a26da383c3cd17b91c1617b8d128b470d742d146ed868a27ca348c27f059117b639385ec82730d3409c80c902f919ce38d872908cd193e31c89ff0416283231cc9fb165e083c59e460d96c22edc1078a1a891718141c3439d873a122a21fc4b306ba119c0a0843e8407183410181f7183d18365e581eb179116d62da81f903ee2f522dacc3d041e2f2a2d1c23304c2346406e857b0b461cf22d2c06503c9168e6738eca8b070dcc03c41bb86de06ea21cc0c904a510462d185a50c163762117c27f0382340c2ef822e849f0ce42f4422f84fe340c1b385e103c506ee2c185810e3d06162cd81bb055504166d58696819f15ec2cf866080f30bf419c80790d02033c1a78135020a09fc1b3860d054a1644289822f06ae0dec0c2868d0d1e07643948ced059617a42cf846f0bed08be067810500f2201413f860d069e04d4152851306ce05ac12789e1094616d4416819583b20b2a082c0cf026a0d3c03c868101e6257c4d189c106a6112c21c822f032a23ec34b80df0c9a193c35786390152041448389cc845f1d0c49340cf80f21a0419c822f04fe10441ab80cf06f517be674850a882308bc03c86810bce23ec20889e08bcf0ce418ec3550bcd08be03c86810672268c1a9871706f5061619c8705038e0dec022868f030a33b424685e8832b065404781b9063a17341174195869e0db47058ec919f236340ca45e786f61a3429acce90d2d142e1aa8696889b121421fcce70311033e1b3868d0d1e33a43948645019e21dc25c83fd890a3a240c440cf8d1a1ca4067430b8c8a09c4347837a812f069c3a54079869a0ce403c85ef0c0e2bb404b813506160ff440088050366113421f82a511f609fc21389a2861704d41ab833906f61a3c676844d06162d24681444d869a1c1a185c35706720dec402844d11f60d5c3468ce909720c2a226c927087e318416c87c6812f08cc19c89fd00f20d5c04b88b2884f0d5c213443f869a0db47648cf9016e032423a84790a6a241401141079d96350c39e40cf86ce053416684b51d2501e64f08233069a17741b7890513f205ac09a8d0f019e01e41fe8673100a06cc682831d0192142c0e585810add01e61a689f9026a033c1b785dd02d634046818339020e1bb41bd868f0d2233b431c85e700f1041e1a685dd06de05ac687890509763b2467780c9100a1f6a03cc94701e6113419c89c1124e268c4e6881105b201e424e843f1206041c2f583b307f233424fcc233067227e44fec3fd0ce622cc6828561094202842f58d17038927e64fc835513fa104447d49fd86a6268a4fcc33906f61a3c45989f399da191425081c50bd602842b08e208bcf06cc2f340978672025c1bd49ef891a33ea11bc5e1046e0cba0e0c34d0382166c15344278e361c9c13cc4270cad096e0a5825a84631644155409789420d3411e868f04f2191467681c5014e33dc2f5809709f208c24f4c06301251c1e0d987068e2f1a3c322895f0b6222ca067c0cf0e2d279621c89c092a70ee463749478382166c155490781421c5a43bc8c90b6221da383c2a50bcf0aac0ea85910ac2179a2acc4a10bd508c62ac82310e0e15a213cc68f0d1a059c24082790d0d24160b782811a01236e250834511b605d23edc0ef0fb5240e0df813705551a2e75f868b0151236e68b8cf6916f06fc6c54855897633d2416c34f0c1a04d40c282a501963b32054c49d0ace02a2408c5910bd212644eb47db81da008a3d5c1310045185630a857e8f2f00a410783c68ef7201440084ec849f1a044e6824f12bd1dde2e1866086170c2c47d474b8502008a3a1c2d919791c7e1a68d011a1e0a0c276471789460612388c1db01de0992382c27304e2241a371c2630dc6099a2dac36f0bba16d42d986fd9a1e37e419746ed86aa0d4c46d46e380d6079236dc283065d1a8e2248c808d2f037c25b818a8d0309c44af4673869a0ff40d986348cc312ec1b886028cbf160c27643fd84e6249a054c0a9086a0ff232ec3531a11195e34a837887cb16041f2430b81be062a127c3391d7e093c393830b0d2a0dea329c1410c7b12cc0c445b189423b620f1c4ed0b56078c16545ab8b5616c4276463584660952314c1f31401073e02a81ce8c4f147c37e462587a2371230ec51d1c5d185e1eb847688db129c236461188663b9a306c34f1d4d016e02d81d28b9f067c308427d833e09f2118c19d046112261a08488890b12e4242446786b6119a0e2c345038916fe033879a8b5b00e471d45a980c239e22c5c4991d6915fe01b8de48ae70d0c760456b86a23a3a2adc1f51b3914f602f86288a6b05b434b41138a1e044a291c3990eed14460268e1489930884740449f86de160c0ee8d188913127c776448586ba17da240c3450942191467681751d4a33da23dc1d91b21119e2588e9888ab126c76c4427897233a439481890572) (q (ReplayFast.packedGroup 6 0x15442f085df09da2cb42e28a18965b27dc594c321064e167c15b82cb0f9928ee2f085df073228ea592c1d10a8608b2590c1e70a8d2c5670486f4956f0fe41d4452980aa14a205fc5e10bba02fa2dbc53b0b6d2ab61ed8e4c955301541cc85e10bbe17740d08b1f09da13bc5548aad0b6e023455b4aad8bbe17745564aa98bbe17745548aad8b6e2ed2554c5df0bba0f6c2db8b7c8a9b13d473741d182b215340e8821d0426079c5908b151c962c945a88b17155a2d945548db8964b0f345674b2180ce084c19583211bbe098a554c6e909ea354a2d4c3cd15a515361108ada83a30874109822103ce2c8437481d116ae2c742a68ab10b522e1c58d8d568b53074411081e716421ba410985a91639153602e8e6483a32c84374821d03ce1534596851f164a2aa45948ab7056e0742594c2d10b522ab2592c51f00ba074a2a6c1e70426153437b8d31164a145c28f8b2916292c965908b25165a079c7034b2d84262afa594c213073217842ef81a1163e13b45898513164e15fc0aa8a82964b084c1e18ad300c22afa590c22103ce1bd42a68ada963f17842ef81a1072e14542764b1b86560c8458cc53704c52c5628e851f162d2c4627a84f316f12c3629581e900b633c400b4b0980c22bf2583c24917d92c16032803f0426024a0d7c4f5035d2c0e1a5817c95ff0a5430a4afd8a3e35c257dc355095a358a0ddc5dd037529ae06f843b14d51c6634986b50e3117fe1b285fe8ccb016c04c86310cc92be60f58cb695ef009c0f98dc88e7f00ac39f4af380aa07cc03f4af18a5635fa2c3c3f90066161c6db4ae1984630d40f68bce954b2a9475c431f89560c7a56ecdd3097d28b625084bd1a5633da390c36d097637ac0c981470fb5185e6af84c486ef0b541bb44518b161654390418d86ba0632070c20701c10f960fa861686530bb4516423b84760f92144c28908a10c5e194800d0ac20c5c12c4a13807239120e5ca13039529661a88eaa90230cdc408416f82de296256cc4ab1ab6130256ac3430bd123961a0817691ab235423388e4902320440bb48f9895612b425388f895a312040e2832319c91a4634884c2959b14fc2764ac78956358a55ec3371ac52abe1a08174954b3a7c398431f863e130a550c3571ac52a5e00d800f01a922de0d08a9684ab0d3412a88b704b1193e1ab8d5c8c7318e43278209041a2d5a54fc33702ed2a5e0d28254920f0ce448345778a1e15da500ca011b1919fe2b0800c85830d6c33f82c091471254248848f11450e7e255839e873b0a04193828307392a46251840a951f04f403547ab86a63582310c1a10f55061e2568621030d030606080229517143c73f47ab8346089201ec03d0f5516ce1b585b3050d2a1e033803f01251a46325818880d712b476d818880d301a40358690950b07ac610474b9a1e1d2c19741b1818a06c2540cced1d7d29ae25683550986192c0c5458d83ea16a22acc4ad06aa3b721c3c4a708d10bee2b383431d21041e3948ce904660d9c08342c78122045a145c3450c8a33b40e28559014229aa0f0c14f03c20b3a13bc2ef03b2375c13b418585f6061212ec0c9026605f208fc22906960e1c1b884bb03260b1c6f580d702d6177412e811f0b1a0a2a0bcc33d093605e253cc4a3026629e2516c149145929f601d816294170d241b08a0a87fb0d9c1fe4a7b8626060a53cc0cb02fd29de19c85ea88f70d2c6fb444d86ce07641ae84b908f611341654a239446257a0dac989116629344eb40cd836a0332538c57b0b1d0a5e14b8cfe94df143c2b74a6b8ac2095a066c0cd04a5299e340868e94c333a434b4287850e0b2a2d1c1d906ce168a2c7c1d906ce3462228c4510b1d297630389e581e6112c4f28c8094b70764177821894b3177c144832e94ab138c273858494a333a43948106949b265c68b858a949326ac32b42278342068c1134a4586c63ab2520c1b5019a095a142c285059928ce1c88a32947f0b546224a3b8a6213b251bc313059928ce0308dbb0b5128c651882768bff18142ff4a31864611ea4d5c345135528b6142847a84bb097419742bf86b6169c15f84668d2f0d7434b4a2b83c20982513c50903910ff6674872907fa0c8c0834a0b84661a04396864d020d26ae3228ced19fe0a5467b4297852e33da4cbc33d093604ac0ba4299894204ac14c48018d1e1cf61a983788d030d14250864519da1a02083c35d020d194e1ac86528d03071468a85ea8cbf013470b438586c20e122f6c4a1068a17b40e24043808a010c15245818b02197a00ac26704c601ac6c3400b802a002c06a458389720d740c442f786ba1cf203cc80105ee160c07980790d02112c4f28c4a92870d3c245407980f20db4671493d941600fc152407990023a3403c448b826a27e4764407985fa200403c836f068e122a082c3471b0101e62c181051c1624f403c89431356159c30384d7191924f60828ec91c1604d41a785831a22278447d80f3144e04f41ae84b9031219343288ced0e6228ac233893d1d7e265a515c9c91d7e256a513c1630076365404941058b060412511c5671399288611c80b91b79041647d89a312be041445946818d0226da50ec57b01ba0992509c1a51e05283e765835d09723a5a505c2a513e6071a504c50f0ae11c4e13f859b0b32078a2d8c5e10e25041608285b0940b27fc03782608577) (ReplayFast.packedGroup 6 0x9c2e68ba508b2248a10ac1c3006e04b40138215043e2e7210ac1c3006e04b40138215043f0fcc49042158a3a017c01b801b1b4211645d285cb1751070e01b812d0bc2070c5378b9e838700dc0968215011a070c5d6421580be0e8c00d8625035e085410f43a38b9617345db8625177e009c4848a52843f009c5de8909149d017e02f81f7806e2b5a0ebc033156d02362f08a6e80bf075c01b812d03ee0fcc1fa808d00bd070e284801b004e17842ef81a1038502360138509003617842ef81a1011a24240e1c419177614b43bf84ec811b14242f0856f148d017e1fa83f3004e006c0e1891b07460e9402f808d1486279c02b81af0df63814731408d804e087a02fc0270036055410f8a351486289402f808d08320844517825f1495087e4848ade8423106c50f41c3804e397c00d81f1053a143c0e18bbc83ef00dc096801b004e24620ebc1d70bae2a6a0ebc1d70b962a6a0ebc01b004e0c641938a990552070a01bc1d703ee00dc00d802715de24742e18b5f04162b0a040c057005202020fbc0370b8e2baa0e1c91b0b2a242a001c4f50b12151437b8d31043e0eac1d38003142103ee2c38a42815b107c33c4071859607dc6b4403783ae00dc293801b004e17840568b7509ea01c45dd89090a1e15bc0e18a4a80e313d4293801b004e17742a286f70dea1a9429e8ab502b228540388b44815b149c00d85e10bba161429c80ad0dea03ec58984f50a8903ee293801b0de6151427a8b32815b006c352853d0dd202b42c680d913f6056455340ad8036009c551815913ee2c2c106891c80e334c42938391041a222401689290f0a0ea42d085630dd500de03880ad09aa075c07d85270b3e006c01380371622176c2a286f71a6207c45e38b810cce2a6a0f8c0491c7900de1db8071015a13540eb80fb0b3e15ec2a085270036009c2f08e5f0ba22e0454d84f5006e151437b86f51a621a941d4853d07d62ae42b7806f177e0fe4529879b0c1a0f1c50d40fb8bba181c2eb80fa83af01c456d40fb86320c841c140ad815a06842ef85e109da006c3f140ad80e2144c28784ef0a4e006c0568bad16e22ef42a286f70dea34c435286670a7a2a540ab8ab2815b155428984ef0a4e167c038842f0722006c07d89e3176616240eb85f10be62edc2eb8b57042207c435386eb033a067c3ff85e30bca02b425e41f18a7a055c55841d78bba270a07dc5550a4e0e442a286f50e121f8430589bf0b4203ea0e1c3eb00661a841d440718a12009c19583211b821804131404f86560c64038401b9c96006c0278ad313e20f3c567412d804e121c23c840d1212102a038c10f04b1006e00d832100c601941958260803700fc0278027003613640e48319064e01c42e68adb0b520e5c567401b804e0c6419381f1004e00fc049812d00360c6419381a102ba05840eb80b313f2070a0ebc027007e121c1958093025a15340b0815d0bc20c6423c8327081a075c49e89f30ade09622a6c79b021a027a096c03f064e120c0d0812c89a7066c519412d825a008a0ebc02706560c640e181c90a1e0962096c15902ba0482027c04f159e04b40eb802706320c9c0f8c65f0e3a01c2096c04f04a207c45b68251034214540dc8b1d004e144459e81f3025907c602784d303e208340fd854d034214542cec1b9161507c672581f10a9b366c58941f18a3e01542a386f50dd2373c1588de703e22aac15e8b7c89a7013c7258b110b962e020ebc04f1c96280a027c1a1009e06e42ef85e107322c6c276407182ba0584154404f85460f6c289850f09ea0e3c19083271c4a013c038807300ce27b44fb8a11142e147c05f8a150aaa075c50c85c7059207c20ebc19b0b120af4269866903ad0a8e1288ada807b0cac243832709060434087809f004600f40ac812084a306842848a3a83e3177c2ee85b6804f009c6cd81f0842b347c2bf421197662db45da8a930b122bfa013c02715a507460168df4837317842ef83991599009e0e8802713e1000e2b180030dd5009e01381f1042a2b6a013c1f1004e077458f402787aa015c0f8821103ce2ab40138b2f169a2d7412881b9036606bc01686f70df634c418d819900fe0fac07980ff01f228d46c68a64804f079c2a6802684a3144c2ef859c804f2ab45bc8b3307aa147402b81e7004e1aac354862b0df602045c4870b005228e45b88a890546044a013caad16f2144c0f88b3307aa147402b81e70b7a2aac0138a3904a21bec18d80810052055c54442518bc21c2c1288b70804f0f542ef85dd004e03fc5c4867506362dc437d8d5116ea1d0c41745bd8a7a16f45be4aad959e079c1ea80571b8e1bec18d8aac83e307c455f4a098b8e2caa0f8c1f103a227c2333c3cd0afd09461288a08843f13d41ed8dae83e32c9437486f50cce0c6c10f851f1592079c2e88b210a8e015427884f303e22d1c5de83dd15ee36c45274b219592174459286e90dea087c28f8b11164107c627884f3177a07c45d24b2581b2087e564821f15b504b611e8b1f0a2a015459e853717622c9452186ef173a040c0964b25963e14dc5d8823d00aa2cf407f812c95932b245928ada959315440d0850914762cb456485e10bbe0c841938b1f09da2ca458b85c505962e5415b87cc96532ca41e787e295e3337c5784b29965217145be4b2996522c4a596cb25159207440d08a0d0a12))))) (q (q (q (ReplayFast.packedGroup 6 0xfe42b78c82825b1f8c1cc810118e231dc1ed8bd30732170c2eb85cb18ea3164639812d02ba300c624845904161e02096c5890732079c0968c27042630e41cc815d02b2300c3208c10825b0e6401c829308a6196c387859702ba300a080c3990202174c63b41018202138426c83cf0ba62f642e285cd0bb23254649855318c2079c110821b1862310c38280391b4e33c42294101872e174c63640fb8fc602fe05f85d307320e5c07d8c6307a2319a07dc3cb07ae31c205fc399072e31b41e58c76811b0f6c3834073833a067c187407189521302033c35706f1017e3a480790f71013e21987ea808b10ec39a403f8c8a33b438b845919ed00f62c8812311b500de27d81d6804f08040fe8c5a803701340008523053d000e1a28d090de10006725805f1b36000c02f8251000200f400d802716da2cf458e802d09f60fcc08183a30751009e2788027043e2c4a013c03d0006000400d81d11a621bdc3138027041e2c3c6f8851b1411009e00d8001000600f46f681d08007006c013891d0006017c128800103422cf45a081fb0a1e1672001c05f04a2000401e842f025a08340468bac800300f4217812d006e009c195831903420004284825116ca281c01f84c9144e013c5c5825907e601145c78255000501162f085df0a5a1fac2764001806e00045694003883a29b2000c03d085e04b40008003008a0234508404f807a10bc096808c808b00f4217812d0036009c0d0804516e2242428781c3147206e4599823d162607d408086f8808b00f4217812d0036009c190832705a2013c02281590cde0fd454e8993157e0af45754045804e2b7c4848a28800700041cc85e10656177c19081a1175a143c0dc8b1909d90006001804515b62b3c0138321064e0004337804f85a205640b082cc800300f41f98399085e04b400d80270bc2177c0d0804f0a6e13b42898001164e05742a78a82800300040fa81f90749000628f84f10a921bdc6988df500022bf2027cb23168a07d44904045800600f4217812d0036009c5068a15140613c41f980451be21bdc6988df5000209d44fb870d13f50116506851f0a3627dc50c8073058a18e44904003809e27ec01e804f14060fcc1c78a0d0a3213c42bd8561073210bc096801b004e0cac19083270906161c4f3892100ce098c022863900da34bc16281cb0ba2048450c8a17053a000c2ca897a80cf15ec195832104cd013e027803f0af6009c19081a1037234640e3404f80ce389201ec0370036009c56b803d0ac202fc038804f170e2db450684fb158616fc07d81f6809f009c2848251140e13246e0804f03e62e3a038c0bf006e066c5c380710baa2e62038c03716a2142400d80270bc2177c0d0807109da2cdc104877e80e32d4419083270a5e14cc5ca8071162d066e15180bf806e07240cd8b65017e2dd20cdc1c9033600dc56981f7017e28520fbcde115c5066e01b819b03ee175c5cc41f7806e2d4410781f68337072456b803d0036009c10880bf005a0e3c27885dd1b362c8c0cd851f03f6015431386f70dea34c437485c70332373c48f8bc50ac6104210fc1fb00aa2bf2108c1c915ae00f427880bf0a86006c0138321064e2d6c10782111aae366c1648ab51646243c15c8aa8842314fc29d8b230a522f120f9c03f0af6009c1958321160a27a413541c980be0cac190857b1b36098a02fc03715a500f601b801b004e00f45b28b8b1212143c51e8b37006607cc5c3821f140e00fc0e4828d0422082c5a8838d053a2e4c02f8a8c8423009c4848a3d006607cc5c383a7171e006c6e586f71a6208421d3c027043e281c545823d121228f401981f3170e13d459b801b011a0fac0cc869d1a6218c437b809914da097c58b81f51cd9087e0138909147a00cc0f98b87166e006c2f085dd041a03fc10f8dcb171e02346ee83eb162e06641d1c69b15e5087e0138909147a006c5e141f3966e009c4848a3d0a1e006c10f8a0703e6180458b41f381fe17842ee81f300aa2bcc31186e90a4a0ebc5c7421f804e0cac1908dcd1b82098a01ec01b004e17842ef81a10732094410f8b6d175a24242878a43037213b459e8033163a145c1618a0d007e019c543803d03910b0e0f980ff00aa38c4579421f83ee366c561821583ea2afa108c19907d602320fbc01b004e24720e1c5e10aed017e27a857f0c2a34c42678dee806f07dc2f085dd043e0ebc0e18027006e0fcc1fa805f175a2424521405f843e070c01b83f5004e0e9c02f89090421017e02f821e806f00dc096821480bf017c1d3841b0a3a006c0138a750746298c29c820d041627ac5328ddb058629fc52b8d9f0a790e9e02f825f074e2c2c106820b13ee058458743a780be07ec0fa81f913f60e960b08b2e874729cc53181f514bd095601f8479021233ec6c5421f8386106401b812d011a2eec1f98215803626f20e1c037025a17841d18b6d0a12087c01b8b69038608542b083a316da142401b8b69025a17842ef81a10a5a13b412a8a3907ee1faa12ac02707462db428481a10bbe178429684ed002607240e3825f1626017c01b812d065611e459981f31406042467d8254842b00dc10a8b68874700dc5b4805f0832106c5ba8a6904be2c4c0fa8b3280bf017c567421f8ade2dc210ac41b14d1070e20c8b7480bf00dc096801b004e070c02f83f31231017e10a805f006e) (ReplayFast.packedGroup 6 0x13540f1405180a2108213ec55b1aea39ea08dc11b056609f431f814488a3123c26040db8e2e036c0e2441f889e129c23543e98292053c060410b8216363204ec55d013a0fa2009c0130e41025e0098096883b004c3a5425b8026096a209c0130e2510460098580881f004c3ed41bb802606ea206c0130df908be009822e8397004c0e5416580260592205c013105d078e00981e287f3004c2d540b3802602ca1e5c0131b090e9e00984ec8047004c0114397892612ac1e543218932114209dc32102760c641c18aef0bba181a1c6c695064f0b5439e4307926e159c4bd42c58a0a15c2158c0550e7d071e10081e9163904ee2eb8aee820f03dc083406988760df2021c01306ce08cc13f8d03120a05c418b8043004601a45154107840218ca060c013016a0302078c013017a325a05fc0130b661602022c2db04da0c1a009c805008a004a027c2e51c4d009e16983fc8043108c6ff40138fc6202c4028013017e131436e8021004e041c3e64027809e202c4028729004e067a010c04f100a202c05f84c50dba1ca40cf86e70d2a0084013c5a70ff500864058013009e0d5c40284c50dba33a439484c7033e04f42cf87a9066a27f41bc87cd04da0b4c16781d90f11004e0098772803f09c44fe401984fa1a1a009c327003e2014013814d0d9e0da41c683970562013c01080190026130417886dd0e523ae4075859f1c6e0b4409d809302c5009e1cb82b109821b743948027038d007e4028493008a007c03886dd0e521b7c67680f1100a011416287df0fca33ec233847519ea1f021cdc0eb0d9d02b6258844f091e12f436e87290d9217dc2fa8469061a02b21ccc4c314c21b72170c3570956124c17041c3892a10946af805e833b0db474a41018d7a1092078c6070201017e19b8066809f1f6400fc01f100a013c022880a803f007c0ce8805091a12542b5875c809f03c43b9835d100a12b4027819d074e130c36e8ce91a7a062a027c01f100a0e6c027401f80be007c078c363033a0d241d384e10466344c70183010dc5007e1d3819d003e0064078880503860e6431b844917f231f42148c6e87ef0d8468c43f38186094a1d7c72b075e07f410081e919710ebe1d781eb10ed0e5e25584a70ff906761cb844b03390e965288d4086cb0d942fe4397872e0e6e761805e872f11140cec7a9033a0fcc1fb819d0026007c068839b072e0e9454843f7814206744028ec30eba12542548ee311c90fd606e863a87e70e5c1d2840e87df28dc70143cb8c3217aa1e3c34b1c050676402804f033a2f0463d43af996207bc65f43ad85d2344a1d5cca7195e07d464e43a981ba283a01fc0eb007d04560508114874f0c9c3a140e181c230c21d2c4e509b215c21d1c341049605da1c6c0270ebd0cae1a58382864f011440242e186723582168c2ef1da90b163d7858b0fb90a7e2498a6a853b124c19c8afa808b01141cc804f088a31bc14e87fa82030e5c0808c6c84230d9414f4045808a084416482c5086e1f8a164c0eb1bd50b1616280270ead0b1615884a9097e1b7467487730ca60b143ae84bf0dbe191436e86c919d21fd422789970f7e0bc41048ec7027a131c23583b90f9d0b160138752856312542478754852b1ddc06b4045808a08a43fd83710976112c0c9815905290ab61ea8bda852b1d3c3f1843b05290a8e1a98d64852b0ee414a42298ba61714114429f8c0a34d2022c01f003203c422583990ff60a7c02289530ec90a7e225874f0732037c21d8bff053b0ee43f1429587320e5c66c808d19b909d66fe84be84d71acc37042559abe0de2128c3df1bfd08860008e18843f0da40a68e36835706ac1368c9e8437265c363845e8423139426c839b072e128c06284130ad615c20fcc34703f1083e2518ece841309fc1b583ee8407076476a85c5045507ee683817483f309fc17082a883ef0ee463b41f38952075e2198d6683a30d8c7624101873231dc08083cd190d07261018ae0838f1d4c3af84670ead070e21d874e83731b7c676858a833f12ac75c419d8fd6159c3d4419b89fa2c1a00bc249002d04b623a818081f712b41ac869080bf009c3ae403f86da33ba013c7e309c213641cc801900260e5c07d8101055a00fc5678c6318ce0f545e8812d00be131436f864519da1c5c67b802f02c2056462b8c0f0c8230dc0cd8e190b4a30941588c47004e353a0cdc397007e0e6463187e301f60404633805f098a1b7c322871707aa2f440968ced0de233dc2c8816118ae05646078641186e0a540918213188e0a2c155824b0f21017e01f83970732318c3f1810118ce0f545e8819d00be311c1cb81610122315c1058782825b00fc1cb839918c61f8c07d810118ce0f545e88c65038a2fac3228649021e1b7c393815d098a33dc600816100be0a5462b403f8fc603ec080812d079e0f3463c8bd502c2316c01f80a1021e07140ae86450c92301c36f8727098a33dc14a805e807f1f8c09683cd01f604041e78bd502c2316c5f780330336067c0ae8159180e304c08c803f0dbe131402f819d949a1fca01fc03f13561a7c0ce419f8fc6040409683cd17de139426c8c4d033e08f412585711905067e3f1812d079a03ec08083cf17aa31e40868bfb189a2fbc0cd803309ca138426c84e9013218c434e819d0dbe13143bd419d99da00fc67b84ff0759066e27284d907d6)) (q (ReplayFast.packedGroup 6 0x95608e889a813b100404e422f86ce104a115c3250739089e173822e84370ff434641a784aa13020d2c2d30cad00f601e87d70f4e06860d183f70436177452a403d807a1e9a09dc36f065d00f609d81a7034213643ac833705161a3c00182d3045613743c38a5b0f95000e3ac803d000504ee139874d034a068414b813b066e1d6209dc2910ee206840d2829703460d54113836f0eb2098425b80dd0276062a113c22710110a5e1a883f2844f068c113805d06ce0b643e5405d80ba1e7a113c1a3034a098c130857b075107be0d182c5044e32dc0f78cca844f07a41008cba81a30684068421b86c2139210cc357158d071e1a282d906f1000e3ac81c70f7a2934001821913561b7c1ec87ec8433293419b81a3034e086c3cf873d0ed208643e1421b866e068414b868e8007293424a833702ce068416982f10f860d4c39e827b000620443468687048a08ac3d041c78eb21ed452687ee82f7165410d413b8516193201ec34d034e0684153803d054901763468ce90e520af2008c1e7003a136c00881a1060a0d7c1138621038e017414683b502760574155413b834606842e485bb196e329c6628ccf198e0adc28180391c69017618282270b8a0074182835f044e071c31081a300ba0554167817b02761cea02ec30506be089c31081e7063200740e3815900b90c662eb8318842b124c10a41eb89be07ac5f143198ba6089a180c493049d0af617b8a1d1d950a460d181a506da0cc2126c4ab0bf1085634980fd8d6a01a202eccc50346068460e8cb7194e303402e82b5052200d407e8d4f199e16ec66641c78fae125c3a6417b82f6071c22c8c18838f0af422f8cb082f7330c22f8c1a8107068c0d08ca715f2331200ec361003a0c641c4817b060200742ea80830f0d05ee00e83190705020e0d181a101062cf457a81ef1615020e0d181a1042a071c580401d803a020c1c08ea081071e9c04181a5034e0cbc0d08abb04922b0200ec7a7070600740d081a301a30ebc0f384e309b6154a00ec3ab01060d1c1a5838b0f0e089c2e487bd01221d6400881a1003a03443a6824d014a05ea126c4e1049a092c65244e197ea09245fb43ab9d42068c0d281a703420eac19789f507060c043c343ab8702068c0d083ab0ba60eba1d5c3810c421e1a198c0eb04c1020e00680831a1d0b160d181a10755020e04184e709b60b1427684e709b6068c0f48571187d0b160d084e709b615c4616408386960d1c04182c50eea1de43a884e709b60684181857118ba30b427084ea858b0d2c1a38301034600440d2801d044e0b14068810904c1020e04184ef0ee9020e0d181a101060d2c19887510942139c26d81a10de21c9430f84e902ed13be0d181a101050b1627382c503422fc462e838b185a13842e4878d05263222276c571189d13ae14985ec89cb06940d38349116e19fc197421b889e086a26ec79f0ee10a5e3228ced13560a5c61144d989ce136c31b83510ade22da09dc1a3034204ec62a8c45186630842e485c118a219dc629449784e21e9a1afc0910c4108ae145880083db125c1ef867a83d709245f3417b97c60a4c5f4413b827605640bd81a3034e364209dc17b027606840d1822b034e0d9c2e282ca82f70bbc09dc0f309ca05ec09d877505d61e4c13981ec82771dd40f584dd0022007406880d50eea04ec3c98e0b05b61e320bdc17b0f0d04ee0b5835f069604ec687417b82f609bc26c84dc83d7068c0d08be317ca07ac5f4417b89da13940bd82eb0efa09c45f3417b81e6004400e80d109d605ec1a784ed0ef206842e885d70cd913ae0798011003a034427584ed84de07b2275c2eb02d6138c26d84eb034e1df4138836715861032274c57109c113961b387a709b6068c0d281a109c2346c13144e189be30b41238c4e89bf09341258c2083db068c61981a1184207b40b08bcc89bb068c0d08c23186a07a462244d9834606845428c32881710dc42c426784ce102c13044d588662072228c67103110fd613f82e5055107fe24c866a83ab124c034411d823a3b244b3899d0b161c9435a89a3095211420c0c36d01d6063a08ec1ff11ba268c2678991095204740c0893f066a075406282c9133226942488433154107562678991030224fc08e89a303fe2374050884b087607544d283570c2e27f20eac43b07ea37aa0c0c11d1346030c31b884b089210ec625411d83fe23741b680a11346133c4c8816b023a212c21d827104e624fc48983510c6e08cc4cc844909222b5c034832f0dbe1abc67686110ac2075426a8966823b07fc46e836d1346133c4c887cb0186031416480eb007e24fc4cc89a5031e11d413684910866244c327857b04ce1c4418a80f1023a06020ffc4cf13221374251899909b2212c061893f0ace07fa26ec4dd09be212c0628999127e138454086de89c3268c24884ad1d6d137e49f84cf13220c761388335063913762b586371096266426cc9a30922133c535899089ab162c4ce44cf86960c0c6c044c98d2e192c03442f386c20bca25fc4a708a1126e25386df08a1105e20b84190cd61cb42fa430b866e029418588e4890f123c30c858a83ff123425189a3133210cc254833903fd07ee19b81fb00bd120e1ab839e8437126c095821a88bf0ae415a8cb488b3306c15b8c16815f092c057442199de0ace188818283c71374173827f09be) (q (ReplayFast.packedGroup 6 0x42e01a876a82130e3c1c98491020f1104081c4c104d60fea07fc56707fd03e624984c081eb11fc03d403586c600d465440f183a2047a06cc13d01ba03d2040c39507220202069c69500bd03461c783950b1603062ca8d6c8103020472e40bf9d7e159c39186b307fd02ce19c879e815f3a7423940858096065a02ec36703b2098c02e832305a61132041c2a510e502061c983950cd501fe1b38ed280fb0ce432e824e80f7016c6f9809e80ef13cc3cb4075866a0862032c60506c9018e2d384828007000c1f440618006078a021c0030085016e00180f080af000c0604055800602fa009c0030025014e001825a80a3000c117404d80061042025c003081d011e00182268083000c0b2403d80060fe201cc0030165008e00183a6803b008c001c01d0bae068c0688002806f05f40bf8311006b11d40c9401d806e007411e803d006900de3eb8035000609b401e4035800607bc2ec808280230ccc10c40038f0e000c26c80108007000c0d0801c80071f5c3c3830500060042019c34f036100c62498d390b1500b621d8c808053046402c8608802f0154642801718d600a41ed8bd7079a00e2015c12d032500a602a8c8500522f5c015820d18a500ae0158c530df60c6c37a86e9006231d400b8c6b00522f5c0168055190a01445fe82af0a7e03646204031802e31ac0148bd7005a01546428057035e1bdc37d8d310636066403f83eb01e6381401a402b802e31ac02a8c8509ea364c2a58c7500aa321428f8030805305746048029005631d402a8c85002e31ac0d786f71a6215fc64885cb192900a602a8c850052314a015c03100aa321401581f518a500ae00b8c6b00aa3214015847717f900ae0158c8b00aa321400b8c6b09ea0f0c63a803718fe147c086844707d6101c5f980331a4100de02a8c85002e31ac27a8154805700ac6178055190a147c00b8c6b09ea152437b86f51a621ba401b8bf3008231d4023821d18be36e40ac8c14808f0154642801718d62a1c2df810918fe314c1f28bfc8083005c6358055190a147c27a8b150a9100d62238c7e80370f3c0404017802e006c6d48c848037005c7208c91006a006c279804b0c1e392c7588c5307d630bc6458249052606b432c8d3f0e061bdc2668568806b317c2eb8c948037005c0f3801b18be00d4617820702b62f5a01ac51503e1006e102801a802f005c62940319b363102014c20b0081005e00b801b9c9630ba00bc01b17fa01546428c09006a005c27b8201188200a45eb804d1916143401886f71a7e231436b8bf3047a011c204810b010a31fc0298c8e80632f5c642820100b600c463a405b802e2cfc620404d97ae005c6208c85040200d40cd8d3f0dee00c459f8c7480630f5472a4029802e31046428201006234fc37b8b3f005231d2018c201118a1b5c0cd8bf3047a322c2048d98805313dc28e85468037006c6178055190a302401a80171882041c5f980291b3631d2014c51d040213dc6d88c8b1c1e066a00dc0dd1812145402d802f00522fcc5eb801b006231d420d86ef18fd006e28a804d15d2006a02dc515009a2ba40308bd700c6006e10980650036016c110406380c22f5c28a80dd00aa3214620855b0cc618bc0188c75083631fc10b8d470dde322c1f58bf301ee0254057406180aa0184642405b98ea14e402d4061841a09f462080f91a8e366c63a86750836322c2018c7e80b710a464740558ba63252020c16118bd00ae629801780562f5c00b8039878631d2018cde104c900ae01c8c6b005600c201cc055002e31d40f48039190a0104292855b191e39c45fe40418056198c69f88c503362fcc6d88c8a8073005c63a80391c722ff201cc01718ea14c40158d57182a073c2ec8c5e8063005c63a81e90062066c645804100723212020c1e90a3e0f6c111403980ee005c63a81a9039a14c403a403180aa195437481d30a2e0f0200bc1a900b6005c0188bd700560f4c1e78c7f18d6390c2838bf301fe17645eb81cd044a37043148c8e8063016c295806103d200c4635803902c2317c0e986631a7e114c069403180b6010428383b4802f016c0d4806317ae043c63f801718d6085c7218c8b04ae07ac4a6401780b6018c5eb810f18fe00c41db81e900fa005a031c52b005601ec63f806305862fca03dc52b00c207a40818e310561018e015805b03d2390c63585031c12195434c819b17da16b4645823d07d6135a02dcc8503da321429581e9035207341ea83d1079a2f5c63f8c6b0062091c020807b118a018c32a8bfd0dd2016a123cc8517e607b41e68c6b080a396a111c2230dd20362111c4f71b4907b627b81e91611043e0f4810f175632120aacb150c39043e0f4841b17fa018c0878bf30076382408486550d32284c6358db11c1a322c11184fd0336092462f8035035a30241498e411921043e0f4852b00c21aec28080d2806314ac0f4810f021a2fcc5fe82470062016c3328b0d0cc60fac6358d3f1bc61b5c642407d82aa302403e80d38b9a324200bcc7502c2305428181e9039a2b9c62f82cf0db20ad43318af1108a34c469f846108ca034c2d680171cfa10d40f640538a32040c1ee84191c9231d40298dd1182906460c8818f08ea0aca152c58b10e90a5e19b8d60845f0b9c1174291882a29620e8c34703a102361eb808c85170d241c2420985ce08220c6c4b90319) (ReplayFast.packedGroup 6 0xd5c1a988de83c7109447e4143828618b20e9c495091e22720e8c48f1151073e2558aa483631b7c373869502b906860d080bb003906be219886082771774119813a835b0d5c36e82790dcd06a6427858b107106860d0801c8347172c2eb82a8811b2f7c04682ad19b102161b6808483430f2c6de419b8b1626c20cbc233032d066613983be832f34140448439032d022617c81b3011209a2064c333064d02de05b80c8832f02dc00e4161895a058426141919352162c4b6418f891e124447441838b2a23a20b2c43310c505160ec82ed050d040e24a8a6a8193032400e40f59162265c4ea4009828a0f1400440a98dce0ccc1c6402d93b600b443480a901ea0d840b282ff0656040a0b2c92504de257207ac0f50059057619c89ab0f3d00b60168869136a276c14f88f681a71b7c37389ab01a5047e1b6823306a2056c01581510096014c38f8cee8057051c097802a805b02a4434811f12ba00b44da827313b622bc49281d506721b7c37386810d2a0c4c1a68a5b130e26844d5873c823f09c44da402d90d218dc0ad844900262974303802c81ef0cf40bb40a981ee21a44da811f0152179c47a40a9823e26d443480a913ba01e448389850d1e33b42c589d0815321a405488ad00f2261452689d0815301e44c284bb067233d4009899f02b629e41a982d512b627241ba86b70151047e08f89b502ba21a20afc15108fa04bc64c411f823e26d44348493067210ec10c89de823f26d425d8cf5023e0d4c4d0415d91ee10ec14e411f823e21a20adc35104b9053e468859511e1047e19c821506f5042e1818d1281ef276c43480f5029e03dc47b895d115e029421d80df02150436086811e81ef084447c88f701ee110c4df40f781ee277a0a7c86901ea10ec0a7810302ab128c6948a79033232a20a7c4d7089231ec4e5856712b903d6181836106920a2c522832b0c0a03d447b412d8c8a2b42014c70302590016002802881b7001406d4009800a00220a1c0050c1104b60028688823f001436a410f800a1b4a086c0050c25042e1bf81c48213012c510410784e201d2081c43b092622bc4ae84a91dbd03fe1b1847b0bae0caa07bc493073103d64ef8a0b115d03c6302867c81cf1a0436f40e38c0a03c206cc6051d4103461ae816919d21ca415d8686819709fc171844c817f1284321871b07461bc205cc4911d6d01b629d806c800b0014401849502ce0e541c98dff0952200a036cd3b079201b40af40af866e05042598450811f023c1948089003901f62cf85fe806f02e4065801c806b0b5403e4005800a1fe2003c4a9085500163ad80d1006e02bc07180351006129c002874108660e3c1c984bd1ace1b7c0038736800b129c057838f072600143e88441097a359c36f8795000f1abc1a88ebd07f500162538007000a0e5426584d107220e4c19c810f032e03e46ff810d0dba1b7c18686b90d9233b46b0838708d617ac15c81430c7e1c042b48441021203dc215403581c602bc1c783931606028401a87470fd202fc21a83fa817f1fc41c783950d5a1ac439486c308b616442ca82110f6e201c0fc84670f9100d60718b03014202bc1c78393094e039c01a87410866040a01ac0af01ea10ec2538395072600d405f8766806b32a423a8391072600d41b180d919dd03d62538b0301420e3c1c9810681cf129c050838f072a0e441c987450fce11041fd86ad0d9219e42358169027a042a071c13502aa04cc057838f072a0e4c2538dff07622b2a05fc16904e902be249849d0fd102060a4814f00b500de06880e7006e12342378471092633ec0574037806e04bc0998123071e0e541c9808108ba1afc36286c90d6602fc05080c301ea1d9c07f8760817f04d405f812d0f6d02fe09a812f0266048c1c8841f027a0594071819081031fc43b580e3023e37ac3e287f70b4e020201bc3950722056c3f8876b0fce129c05f817d006e0d4409e87a308d61b4475f415b82b61fa43b680f5071e0e54764817d0f6e0d442ca87a508b635ac2b940f5817a02c407a415b894e0e541c880bf1d9205f41a8815b0d9611ac09e8037025a1d8a0adc38f072a1b04676845b0b2a1ec475f878e817f028405e80b1018602fc07ac053030102fe1c783930ec202fc3b340e781a212cc0b4838f072a0e4c0738cfb1d92105424680a10cf21ab408787a501fe1fa2073c4b302d2056c057c7f1015e1eda068c4a301a2031467d820f14f204bc07380f50eda12bc3f887b702d202ba07ac12302ba0592073c1830622038c0c78421029603d402940e381ce038a08fc6cf023e038e071801c82cb0e543b583210ec5056e249810e81a303443a28e0b025a1ce2068c15b094e059425180d10ed6382c31b8a790f661e8c19f81970fa632a46938199825e02e40298150832f124c1ca839304e237fc1868d6081a3056c25384a30c6e382c53c80d109260e3c0cb80af0b2a2b2c6798ae4832f0e3c1ca87ad1952048c22e843b15b903462498395072603e40688dff0dce1e3c1868695003d05960ae815a82c314d436e415d82d2129c1c98395092637fa0adce0b02ab1edc09687f082a30db4025818e825b126406840af871e0e541c984990b2a02ba08fc0e702a1043e1ca839302d237fa040c4a7072a0e441c380810c360c34768410d872a0e4c260810d0dba0c2433c410d872a0e4c0d3830d1bfd)))) (q (q (ReplayFast.packedGroup 6 0xbf409a834f02d609fc03083f513e60ada065c0a300da0bf40b9802d019602d406d86dd19d2194c4dc83fd04a9032e0b982f30196036e25f89b081971b7467486531372032c12a40b585fa04d45818e0b00162a5c0de8799105901ce25684c10dba33a43298254804f0d5419a84ad0982069c03980270db901ce19a84ad098206b412a400986aa0d0424a84ad02d213042ac8ad900d61b7436f81ad00b21914039827d0011028e05181530146222c0518493051a02d4002c355068a12b40b484c10ab201ac36f864519da01cc0ba817701b617a42f58129012a13e422b800503fe1bfc1f083df0ad102d60518ec71289028e03680b510f202d4249806d1d8e238c05181e301570d043228ced11ca17ac12582e111f9028e03680b5092612a4479806d06823b1c47184c10e321b7436f86c90c8a33b44728aaf026e17ac05580a30496049427c859308ae1dbc2b2837b06a623dc46e810d02ad03462558357044102d624984ad09821b7c67686dd19d205a4146834315aa17ac05a88a91d8e164c44f83550aea156410884c70032090c02c811a816b12b426086df19da0d0c2f58645074615d405a8ec7136102d61a184ad09821b7c3228ced0bd60e8c2ba8aaf11ca091405180ab0aca2b5427c86dd0d9233a40b4828d0b26049422b8ec702b226e41ae839f15b2034405a41599d8e1f544da8653021a26440abc1f908d5054e03688ca826f33dc56a8870821f10ec0b040ef8282084a037c27f0f8e01dc09b400f82a6003c03781c881c3124c035835d06b2245203bc17104c9003e61585b500de054c0f2800f1c4501b603680770302052c0a380d781d60a4c02b8445058d01de036808b05fa06041cd82c901d6043c0ab8de70c0e2f6463b80770b9a03bc0708c8680ef302c6308c9301ae01dc00b85c5190d022e0c0814b028e0e6c075836d0116024413540ef85420a6c4fc811081af302c6308c93055616243728511188631b43378aff079e31da036c17d02b20bf40be808d1bd60a14036408d8b32035a036c17d05fa03b4077813704520a54016806d04be086422584a70b6a08b40d18883011a28b4288823082b305646d141a3904a2404772887e82fb043c30382b482770c8c18a81a2821f0db417a40e98b4e0d6c1cf40e58bba0dbc482834d018e039418b813a81cb0d3411980c7013e0aa412c81eb01d20072010c16909821b74674835d15b20e7c17b80210b0502d62908ced19ee162467683450de233dc039868709f21554087409f847203941f380b5013d03a6074817c81af166c156804d01ad07760ee855104590ade2cc840c80a316c402842b58896086464042b3887620a2156c59b0b3216e4156426b84d627fa158c341092a05d2157c1af0d450ab60268660855308cc1a6879c854f10dc4d3422580d6050408e41a581160892096c34d06721b7c37381a5025903e610682d301f108866b0828304410a5e24a848f10e9046e08d8686847f10dc47340af85b202ba07cc34d052e03e209fc27f069e04d47648081810208fa00cc355067212b40b48493097e15d4108806b0dba1b7c1368141027e33b416e830104de1a0c2c982430031050e211867881a312b4249839709821b7436f80d10c8a09140e240998286026206dc05901b605d2004c34111ca028c0ba802f00110086231802084fb108c13e42a588ce169c397861b04290a7621d883e84b710ec409406d80da377c330422b894a08aa11bc1d510a1072670f81c8842b12540b3844f015a08542344235914a0954457825b1151087e11a8dbc8383169c23386cd08d905b624a8357061500f61a682fd02da0da413f821f038208dc01e4297825a1b7a148c86708ce211a142ce0b14023b22141c495052d09de247806884cf01a4426416f8ba605ba120c36b0b5e0bc40a4c149050904861898120847f058c048893c82270904121823f17d231740898c22849f15e4709811084370a4c001828a80130494004417d86460a0c133415b84360de2061c23301860a4201cc233007104c617c813081870d440ad80c302fa0a4c0978226842f04cc0bf413183e204c410b403983020e6c1b680eb028e052c127803905250896043801c837b09fc4a1414585e216bc0f0809104ee07641948225028a01fc07281bd003907c611981f0852702440884137826204dc00e41f1811207c2145c2ed146106fe0df801c850f19cc75f427d895e3b5a13cca670165036e08c80da84eb1a54059426f892629da086c3bb077a0432135c239003909a6465826d118106f60de804c84cb08e41174263866a0ccc49c410f8b9e043a12ec4a71acd029e26086df0c8a029a12dc4330b4e02b2127c0eb140a0602124c68d017e27f2021c047065a010a123c5ef0d1908be1b38d7c844f0394074801c80870b9c021422386221a02110c33510e1087675f88ca817312a405c40af86b202ba10cc43b081506be21d81ae828b0d9c0a24217869a3aca0f4c35503d101861b38060842b12d420b421386aa1142101c2ef0405071e1a981c680870d34021421189260ce40d3416588760592106c495066e069a103c433135907e609e820883eb0d3409641f1807234120d0c33f1b2d04b66768ea9025905be17f822c819b08cc06682330ada076c026816f034107be37885eb067e22520f6c6f110f107ae12c850f04a5078e36f81e283d3) (q (ReplayFast.packedGroup 6 0x7c04181750246022c1aa8061078607da045c00f0156230a041c493001e020c4438027112d01d60078075130d01f644f807b932e26c201dc01f001e01ec26286dd0dbe1b9c39486450d2a261c07a807d0076263a03dc01f00f6131436e86df0dce1ca4322869500fa03544cb889e80fb07a419980c906f2095416d8997122101ee26286dd19d201d600788d30ca6259a039c2f103c20d9c0a4801c8013007c00788cd12e625d44b58891001224ba026c33b06ae01d41478066807f003c44a4025891225ea00fc01f009a00fc015802510aa00b425380e3035e01cc6b3895680e721744a78995135209c41514025803e0134164802d094e004c0998025091e00ac6d1813d1bd6038c22481af097a1b74364846d0b3e198412f80731b4604f424784a7097a1b74364846d0b3e19842bd841f0dbe33b435c84d71bd6037400780cf085a06441f18c7b180a30ec6258307024e09cc2694073835e129c018807c809b022c21d804d003e00ac01f802d001e124c039807b067e01241be86dd0dbe1ca467684670bd626542b3893a811700fc026801f005600b4418885d1d7e1c6c3948049052101ee41e89330d1625da039c86712b21a2c4e3404d80f6013401f801f005a12ac2478049035e01cc25e404999ea0534178804908ea04cc53e817e80fb003c41581f3107501ee00f802b94f200ac0a3810900a500ae1b68151032604bc015847d02410136026803f005a129c0b28031001e24e40f9897c809b00fc00f800f095201340aa8853012e25c2026c4a914f20124247804d006210ec21b885a809b003c1318841127225a413887aa809333d40a6815e807f007c01f818101d611d423f814b028e016c03d82170039007e03e801f009203644a0804d003e219477088a880fb007c024804d10aa21944548957092a0c2c1a9899c803f01241b884bb009a007c045802d094e12fc36e86df0d9219144cb807d0169022e00f889f091e01241b884bb009a064c016813d0125007e045804d005a129c25f86df0c8a007c4cb8ee5011f003c49b401f809a00b425f86df19da162c026802d097e1b9c34a808b0092003c443801f06a62154446407d832604f403e408b809a21a425f86df19da1914007808b132e20fa045c58b101d01260458049011e3b844ab408f80920134432408b9152012602680490146022c05689968117022c255836d016a02c40a6808f0b3e00b425584bf1a5a0852058c00f0162032c7708934819712ac0078ee5054a24aa058c0b110d102d600788391dca24b2051c049091e0134051814d011612ac05a89970256190c32281fb0e521b7c16d819f0986167c16882b2816b0d5c255848f001e02d40b6843b039e2af42cf827305a223fa045c00f011602b632286df097e00b2051c48f014602b40808996815b0d5c247800f016a0c2c49b40a3891e003c04586450d1e1b7c05180c904cd028e00788411dc224e2045c9971082115449c4049809a00b424784a9009a0db426086df19da1b74394800f01960534024858b0115023e17483ee8117225c44780a305d202b42cf83ee8093222c007804d01160ccc0a684a909821b9c34a804500920d5c2418067003e167c1698ed51019012602286cf01da05344428329011e0bb40a881630092080a045c08b110d032e007858b112e119c446408b901e225c0518106809b0b24026405788ce191c064404d809a003c045818101d60e6c254813d0196125402b80db022e044421780a109861af407b40db92ca260c4bf897706b6169c219831e81ab26cc01d898c8197224c4558899114e09ec2d382bf05820b5416b81cd113a22040b78714809b123c04580eb0952013402b80d501b60382026c181028e052c1cd80eb0116013406540cf88660f7c25e86dd0d721b2421680cf08d90386007897903e624d206ac4a901aa022c07580db822e044421780a1097a1af40bc40d5889e12a4007808b030203ac1cd813d022e10bc25e86df01aa070477483df12c5035600789391ace25f2065c235116902d6007883e8163129c42082a5106d024e12d84a70125028e21d880e812f10ec0184093897a1b74364807d80fa11b202bc08b030203ac0a58147009b015c088403b88ce26d2005ce0b1d92002c54b8cfb08ea04d41a782fd06de0144416803b01aa024c11c81850db601342af85c30c0501ce36e872908ce0472036c9fd04da220a007c06d001e028c0398135041e124c04b807080e701cc036800f01460144465802d016212fc47940b18dce1a54058835311b902c600f8820812f1b7c676821d11dd01ce036800f0146238c17980b480c32a3c0b1400f814604d40b9800f00a201cc67d820f091a025c03084ad03ae272a04bccfb091a0d54112895c8037006c4ae407381460144007802d092605cc030c35500d6050412a401b80362582028c135069e05ac13f836700a20fd200dc43f04a9003e03680a305fa04d41a7816b00c23b1c7648cfb041e04fc05880bd08f201cc1b7801b09160a0404b808702c6003c48b401b85fa024400d85d3027608b40ed841c80e701840518ec9017a02c417e813f026a083c763806d069e181c00d848b0502025c0438163027a003c070401b85fa3184605828d03ce02440c282df02c62f640ee83b31aae1a146368c770636006a030c0a313de032c016806102e601ca030c36f0bba) (ReplayFast.packedGroup 6 0x25ba00cc055000a00b40218019003621540368073133a07541a9806080e700b4036886480370154002801b10aa204c12a80a903a901c621d84d48087005c01680190086124c535807103620f62038c01b102501be00b802c8037005c037802d001218dc2538019035e124c26186dd19d201b4479850b10c9006600c82c900aa124c00d84c10dbe33b40cd406f823e002200cc055003200b2035c6370011019e036884e80bb191424d405581e20022026c58f03b20152021c28d00e5004e481801280771104477403986660b6c1398374802f00240858005801201340028017095a010c153803b01ca00e201dc4ad092a130c36f805d0dda00ea02ec233095a1254261805d04461b7a026c017095a010c24a8005040e130c36f80090d020d3401cc04d12dd001600b8027008612b424a84c106aa12540308004802f12a402180090072125411f84c30dbe1a041a688d30086002401c801680c30cf436f8a490dcd017625584950749010e004810b0086030c0044043913e010c02cc8a900da22ba021c00900ba229402c8493112a12b4021825500c217741b78905086607c426188830dce0b6413a406180122254021825500ba229402c8339116a06b405c405d80b2124c44a8009018e0ce41a6823301ca343418b8253116a15840008a77045e109c12a4059801200e443c404585ca01ba01ac2ef00c100c61998066804f08f4004401f8176087a00ec25f0199002600484cf0012007400f80d9095a124c0138a4d13b200844e94027915212b4243401f8012036400e84ad0926003c4c380211315007600f800f11a621e400bc8f702f623ca004c0170012251200dc4a7095a238200cc06d1361005e00489b5001226c42538009002e124400f800f089e238c0b4896f004e3afc6b383ed0e35005e00e89ad0013006401a8045011e12b4004894b087a00c44aa40098012006401a8045011e05cc00b806d1291005e19c84ad004a12441aa8169087a01ac0d382d3003601642d7801708c6094202cc06d1339006e256849109861b7400d83fd12c101160078019003a24c44a8806d129d00d600c8058804f030475f4019804e006425681d68033009c00e89cb003a00644e24027803a007c0c78027001e01c403a802d11a201740a78727006a1a5446c8145008a22f203dc06d103d01d6219825c80e723cc03688d280e301c4475406786a60dda013c067001200740b9860709ae32342498567004e273a038c8cf00da23a2033c01f11ee007400f818f11f223f42608357066a1b7437387290d2a09340cf846700ce0dec2bd859f11ba0b4c03f405d9d7e0c040c188ce803b0074016805d001e26c4036896e80bb017400f8071053e01cc36e8ce90a161b7c676800f1186162c463407384ee231a038c05d003a20d202ec05d063a017400e802d10ca006600c806d837212fa02ec05d003e23ca030c36f0b5e065202ec00f003e0074410848f11a6162c07e8724809b00c44d8401d8012083c0978a79018a027c113801d010e044201dc9b3149a25c2004c0090076003c4b78a4d136100ee44f8009809a00ec24a800901ba1562026c04d00b3007c465404d809a00ec00f8070809b00ec004804d01ba12542ac404d8076007c465804d001e007c46980590d1e19144cb88f280b3003c00f88d3003e032402288dd028a2302026c01f001e234c25488fd047e013201dc00901ba003c01d8059095a0d540c58ce90d1a2254199837b111609c4409403b80b212b400480dd06aa062c328873119d21a340078895066603243cf82db007601740a2825480bb095445a8ecb0af60172026c49502ce130c36f86e70c8a1a54670804d153d0026004806100da227c030c00900c201cc0078103107e29344324073803e232c038cee110410186030805880db2514770885080c3222c18e8812807f16bc039402f85b606aa012c2d501dd002601280091146007c00788e3095a130436f8645005e00fc4a08997125900fe24482b1135204ac4b6402f913e009600488a3005e12b426086df0dce1a54012815d00c1009645184c10dbe1914007803f004a24da017c0091146007c017806d00e900be00f809300e9002600481d3003e238c25684c10dbe1914017807b010500be44f8009805e00241aa84ad012e125410684c113561b7a004c009005e007c14b806d80b201c436f86e70c8a1a544cb80c911ae231c02281451175016600f8878805f01b41aa84ad07d6003c01f849505061564260806b0dbe01643228ce1153e0464017809500fa1e2c04c407d895a125426086df19da19141aa8283074607ba036c01f00e90026004801f011601b40e98cdb09821b7c322807c80db10bc04984ad012e125426086df0c8a01b204bc1d100c30d542568333098201ac0d386e7027a0b5416d869500c1024e00f829710f223f41ab848315b203440e1859f0af60b4c16a88dd00ff01fc134408b801e0024217896f003e00fc24a8075095a130436f8645022a2a7a03ac00f11a501b608a80f680c30d5401d828b04a900ee036887c801312a424984bd0dbe191436e8ce9001201f42548493097a1b7c36e8ce90dce1a5430380090c8a032401d82f118c20b6c10d8923132e220a01dc4a9097a1b7c322803b04aa0a4c05080f68013181c00781a1003e261c004807505e20184041c00f12dd018667686450926))) (q (ReplayFast.packedGroup 6 0x13a021c02b0736003201dc72d0e5200ea020c4b7031100fe015800d0006001413f82f110aa00b40078029003e0d54104813d0c7a00f63268ce900771204124834d003900e6061801c806b175c00b400380060bac6ea400385d6000c01a8065000d00d60018d81062a06741b38313059a04f474d80dd006a003c0c6864d19da00de2c58008806b3a34009400387160d9c6c0831305960b3412f8035013e000c0a481a5022100d61b38d8106260b2c0ec80111b020d2426b80011d1a0d9c18982cb04be076412785d3006a00dc651820b195900de10281fd199100d66608cd7040232aa017ca4d001100b613f8ec9026a10541a7808080030004511402b800201e2014c00113b5009e00089cc804b00044d1402380022702010c0010369007e00088b2803712c41ab81670942092467487290b060bdc2428ecb08c6050a00cc00114b90056016800b802a3b1c000801505fa006400d8cfb08ea002c1b68cef050a023452e400b8002006400a801b02d6002c52e401b8002006400a82fd1066006c7058ec906da33ec42f80a108ea0f7c67782850b220bec21888568037000400c801500a220cc424801b10da0a1c705885e8037005400c816b00150066000801505fa04d40b58947001a3b2467d813908f22974119836f037624140e54015800226242678014802f00044f24015802e00140068001003200ac00a40198002006408f801d0d16273200cc001002b005447d40178002001400c800d14ba18dc00f824105e216bc0f080370092006c4dd8e8b002d007e18e801d8002257a00dca79094600fc01a8a21013629ea00cc00105e20124002800d14ba09042d781e10032288c00e801b14ee12744e6401d8002232434588ec803717bc38d401980020d4405b88fb000208cc1aa8247007207ac0268926802f0004464802f117d00560008333096600944d1401380022622008c001124d003e00088fa801b000443540098002275a003c00113c100164db8001800e003c002800906ae0034000812d03a900062498009000a001c037800f000200f40318254801b0014003806f001e0d34006801108ce1a043964011800e003c00b8001007a212a006c01700210026002806f092603a4003800f1d8e000401e8990800b001c03784a7001e004c006800506a603e2002c007001e000401e8005134900060008007001e01bc253801500120d5c07c40098012001c76388e2802b0054004c0071d8e005c004800100de10fc00e4009800e003c1198ec7069a00143038aed15de08ba000c00511fa005c00280010012004e0038ec7002500062498007002e3b1c0008005102a21ec53588a08013040c4374007802e007c003801b0011001e00f8493003212ac26086df0c8a07141a283970e2e33b467b80071302115c77483f10aae164c27c8027053a1eec4b785690c9e15f4014401f800e000444a40198032001e00b8006803700b41a480e707b1005600088788023000440940078926001c00884ab09821b7436f86e70e52191434a8015067a01bc07b899708ce028400483971356158402f8d231319001e24980110956130400a800701a6124c00884ab09821b7c00a8ced035226ac178843b000a181c2258cd4802b000402c4011800a0044037801b13b100460008005115601b4037400d80020052003c3ad001100060068007003e01ac0108009023e01bc000849306ae0dcc079803b063e169c00e4001802200841ab8009023e124c11983510002233c170844104e6357453888b8800305ac000401180420dcc0378009023e03cc02b801d0042002408f803b09260d5c6ae80110af609cc2c788c0800304d41728dfb000208ba010c06b0012047c0c7803b004201bc2538009023e001426186dd0e52042c46a40218012047c1e388e2803f00140038009023e23f2003c06b001a124c2648a6b02d201bc002810f0876037c0348359030e1b7400383df135e0f1c4cd40078d72129c33c8461000d003600b816b001201bc08f810b001a007c01183570042205c31b8047092620642d38071063d0086037801f0926129c01040239072206c023843f1085007e004810b001a01bc08f816b000a21044118637008e124c426814102ca03ea006c009023e007c006806f00f601bc02b835706660024036884705e2168c0ad82db104d007e033806e803701744cb4019800a262a00ac0051169004e00289b8801b21bc002c019001e004c2ee8019001e0dbc482801b00aa001401684a7003a0054006801f0c6e08dc0ea8813104202bc414401f835e124c2614015869a1b7436f801519d233b40d981970c6a194c2b081ec803b095446e884b0206264200ac6e70d2a1b74674865311c620840cc88c0801b00640078055000a08cc1a685dd06de24140d98089032e341431a801f1b0e00542b0809d04c217ec006801d0456340200fc055003200140078233069a0dbc0448d05002a361c157801d04c1004e17e808d0025006e1a682e500ee011413f8dfb0f8e06fa00cc0170012006401684a7092620fc0118895014e25ec00d810311a60a7426186df19da09bc2b0823b0602164432281c501421b9c34a84bb0082259c0e3890d093e290400f82568083006441f8023112a006c081885511a5008e00c883f0926006c535811f11a5007e0db804100460a24042804b003e014a00dc01900aa) (q (ReplayFast.packedGroup 4 0x2f401183b1074231a200bc00b000e0b240078017000600940058a3f0009005e017801f000a000c01282d504f60a3419c8353002e0504014401780822b14326830f022600e2005c0d9000f000c01280070052005c00684670e661a540058003004a001401580c90025002e0038029002e002c0018025001a119c3968645003e04146898013003a02940bc8008802f005c0148003004a001c233872d19da3b1c01b8012802f001c01484b1000600942d380051d721cb400b801f004207d40038029000600940028017003e181c00e801b001e06040a581471bce008c06b83b900220b6466940178962000c01285a71d721cb467680c3003a00dc14380130066009a001c02d002600640078003000a005c0068015003e142c3268ce90d1a057200bc019001e12dc00b803b003e00b400c800f000600141aa801305e216bc12080090b161c6c3938ce90d2a06240c580b3027a037416d82cf0022077c048805b0221005e00c800f005a004c17880070012162c1fe871a8007000c00b8015003d005e00680170032003c1788605000e12841fe8a0b0c863b6400e401990aa006400f803b805a00bc0094019873603fc00c800c805b00ac00682f1007600b400f403b80560034001800504fe0bc4021800f06aa00f401d803f000e160c242813d0b3e) (ReplayFast.packedGroup 3 0x6003401a80008007000417e802100020c1400882fd00260c0c0028003004a030c00e826d006e33f401840018016000401580f3000600940028013002a09ec16a801f05320022000c003004a002c0028353001a000419c8007001e0dec001802500321a32003c2c9000d000600382c90046002c000800f003e005c009800500360044136801d069a09e200dc001001e007c00b801b0025008e0058001001e007c00b8013000a000c01282d90022006e00180250262007405f801999d2194c0144001802e004c20a80331d920024013800109ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21575 : (runProg 6 (evenMask 217) (s21575,get4 s21575 0) p21575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h76 h80 h87 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s21575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,Z5990,Z1002,Z1002⟩,⟨Z1960,(R (R Z7192 u16 16) u80 80),Z1960,Z1960⟩,Z3261⟩,⟨⟨(R Z165 u12 12),(R Z5081 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),Z6182,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3581⟩,⟨⟨Z369,(R Z5317 u100 100),Z369,Z369⟩,⟨(R u124 Z1457 124),Z6380,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u49 Z2531 49),Z3811⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5634 u56 56) u106 106) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1645,(R Z6568 u64 64),Z1645,Z1645⟩,(R u87 Z2828 87),(R Z4288 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4780 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z6034,Z1031,Z1031⟩,⟨(R u39 Z1990 39),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3339⟩,⟨⟨Z247,Z5147,Z247,Z247⟩,⟨Z1351,Z6242,Z1351,Z1351⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7506 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3639⟩,⟨⟨Z455,(R (R Z5386 u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1492 93),Z6434,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2586 49),Z3876⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z6614,Z1723,Z1723⟩,Z3011,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z6078,Z1098,Z1098⟩,⟨Z2045,(R (R Z7421 u16 16) u80 80),Z2045,Z2045⟩,Z3427⟩,⟨⟨Z286,(R (R Z5204 u56 56) u120 120),Z286,Z286⟩,⟨Z1386,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1386,Z1386⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7638 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3708⟩,⟨⟨Z531,(R Z5457 u106 106),Z531,Z531⟩,⟨(R u29 Z1508 29),(R Z6476 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2626,Z4015⟩,⟨⟨Z927,(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),Z927,Z927⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z6690,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,(R u124 Z3083 124),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4872 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6122 u88 88),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2204,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2204,Z2204⟩,Z3498⟩,⟨⟨(R Z321 u23 23),(R Z5262 u107 107),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1440,(R (R Z6334 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2513 113),Z3761⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5505 u56 56) u120 120),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 (R u87 Z1581 87) 93),(R Z6532 u64 64),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,Z2734,Z4195⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6886 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4573 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4718 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,Z5998,Z1006,Z1006⟩,⟨Z1969,(R (R Z7200 u16 16) u80 80),Z1969,Z1969⟩,Z3317⟩,⟨⟨(R u76 Z175 76),Z5093,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1299 93),Z6196,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2326 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩,⟨⟨Z380,(R (R Z5323 u56 56) u120 120),Z380,Z380⟩,⟨(R u29 Z1471 29),(R Z6402 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2552 113),Z3818⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5643 u56 56) u112 112) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6582,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2895 49),(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4795 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R (R Z6044 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z7403 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3357⟩,⟨⟨Z263,(R (R (R Z5174 u56 56) u106 106) u120 120),Z263,Z263⟩,⟨Z1356,Z6252,Z1356,Z1356⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7516,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3649⟩,⟨⟨Z477,(R (R Z5414 u56 56) u120 120),Z477,Z477⟩,⟨(R u93 Z1496 93),Z6442,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2590 49),Z3880⟩,⟨⟨Z883,(R Z5718 u106 106),Z883,Z883⟩,⟨Z1735,(R Z6628 u64 64),Z1735,Z1735⟩,(R u124 Z3026 124),(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4844 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z6086,Z1108,Z1108⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3458⟩,⟨⟨Z290,(R Z5217 u112 112),Z290,Z290⟩,⟨Z1407,(R (R Z6308 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u49 Z2490 49),(R Z7673 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3716⟩,⟨⟨(R u76 Z541 76),(R (R Z5466 u100 100) u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2651 u56 56),(R Z4032 u112 112)⟩,⟨⟨Z933,(R (R Z5802 u107 107) u112 112),Z933,Z933⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z6779 u16 16) u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u124 Z3089 124),(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4890 u56 56) u107 107) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z6132,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2210 u44 44),(R (R Z7448 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3506⟩,⟨⟨(R u87 Z332 87),(R Z5278 u106 106),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u76 Z1445 76),(R (R Z6342 u16 16) u80 80),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2518 113),Z3765⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5597,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6540,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2757 u56 56),(R Z4226 u106 106)⟩,⟨⟨Z990,Z5958,Z990,Z990⟩,⟨(R Z1920 u103 103),(R (R Z6935 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z4603 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4758 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,Z6012,Z1017,Z1017⟩,⟨Z1974,(R (R Z7298 u16 16) u80 80),Z1974,Z1974⟩,Z3323⟩,⟨⟨(R u76 Z184 76),(R Z5117 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1321,Z6210,Z1321,Z1321⟩,⟨(R u45 Z2331 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3617⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5356 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),Z6410,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2556 113),Z3848⟩,⟨⟨(R Z772 u80 80),(R (R Z5659 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6590,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2946,Z4320⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4806 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1065 u23 23),(R Z6054 u88 88),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u39 Z2031 39),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3375⟩,⟨⟨Z275,(R Z5182 u107 107),Z275,Z275⟩,⟨Z1360,Z6272,Z1360,Z1360⟩,⟨(R u45 Z2394 45),(R Z7567 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3674⟩,⟨⟨(R u76 Z488 76),Z5434,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1500,(R Z6454 u88 88),Z1500,Z1500⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨Z907,(R (R (R Z5734 u56 56) u106 106) u120 120),Z907,Z907⟩,⟨(R (R Z1760 u100 100) u106 106),Z6660,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u124 Z3034 124),Z4435⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4855 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z6094,Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3465⟩,⟨⟨Z294,(R Z5241 u107 107),Z294,Z294⟩,⟨Z1411,(R (R Z6314 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u49 Z2500 49),Z7689,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3722⟩,⟨⟨Z555,(R Z5475 u107 107),Z555,Z555⟩,⟨(R u93 Z1534 93),Z6500,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u124 Z2663 124),Z4126⟩,⟨⟨(R Z958 u23 23),(R (R (R Z5838 u106 106) u107 107) u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1824,(R (R Z6783 u16 16) u80 80),Z1824,Z1824⟩,(R u124 (R u108 Z3094 108) 124),Z4519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5058,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,Z6146,Z1215,Z1215⟩,⟨(R u45 Z2301 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3546⟩,⟨⟨(R Z348 u103 103),(R (R Z5292 u106 106) u107 107),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z6350,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u49 Z2523 49),Z3773⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5607,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z6552,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z994,(R (R Z5972 u16 16) u80 80),Z994,Z994⟩,⟨Z1934,(R (R Z6941 u16 16) u80 80),Z1934,Z1934⟩,Z3228,(R (R Z4655 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4772,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,Z6024,Z1024,Z1024⟩,⟨(R u39 Z1983 39),(R Z7332 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3331⟩,⟨⟨(R u1 Z201 1),(R Z5131 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1330,Z6224,Z1330,Z1330⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7490,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3632⟩,⟨⟨(R u1 Z408 1),(R Z5373 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z6418,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2576 49),Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5676 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2976 124),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z6064,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z2037 39),(R (R Z7414 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3395⟩,⟨⟨Z282,Z5195,Z282,Z282⟩,⟨Z1370,(R Z6292 u64 64),Z1370,Z1370⟩,⟨(R u45 Z2398 45),Z7582,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3680⟩,⟨⟨Z502,Z5442,Z502,Z502⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6462 u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2614 113),Z3999⟩,⟨⟨Z923,(R (R Z5749 u56 56) u120 120),Z923,Z923⟩,⟨(R u39 Z1770 39),Z6674,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 Z3079 124),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,(R (R Z7435 u16 16) u80 80),Z2156,Z2156⟩,Z3491⟩,⟨⟨Z298,(R Z5252 u107 107),Z298,Z298⟩,⟨Z1418,(R (R Z6326 u16 16) u80 80),Z1418,Z1418⟩,⟨(R u113 Z2509 113),Z7733,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5493 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1565 29),Z6518,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2688 49),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u87 Z967 87),(R (R (R Z5849 u56 56) u106 106) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1831,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1831,Z1831⟩,(R u124 (R u108 Z3098 108) 124),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z5069 u56 56) u120 120),Z160,Z160⟩,⟨Z1254,Z6156,Z1254,Z1254⟩,⟨(R u109 Z2316 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3555⟩,⟨⟨Z359,(R Z5302 u107 107),Z359,Z359⟩,⟨(R u76 Z1453 76),Z6362,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u49 Z2527 49),Z3795⟩,⟨⟨Z696,(R Z5619 u107 107),Z696,Z696⟩,⟨(R (R Z1629 u16 16) u64 64),Z6560,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2786 u120 120) u126 126),Z4262⟩,⟨⟨Z998,(R Z5982 u88 88),Z998,Z998⟩,⟨Z1943,(R (R Z7074 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z3235 u61 61) u64 64),(R (R (R Z4679 u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1003,Z5992,Z1003,Z1003⟩,⟨Z1962,(R (R Z7193 u16 16) u80 80),Z1962,Z1962⟩,Z3263⟩,⟨⟨(R Z166 u12 12),(R (R Z5084 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1287 93),Z6184,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3582⟩,⟨⟨Z372,Z5318,Z372,Z372⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6382,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u49 Z2532 49),Z3813⟩,⟨⟨(R Z721 u80 80),(R Z5637 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6570,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u87 Z2831 87),(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4783,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,Z6038,Z1035,Z1035⟩,⟨(R u39 Z1993 39),(R (R Z7400 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3351⟩,⟨⟨Z255,(R Z5158 u106 106),Z255,Z255⟩,⟨Z1353,Z6244,Z1353,Z1353⟩,⟨(R u109 Z2364 109),(R Z7507 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3641⟩,⟨⟨Z459,(R (R (R Z5399 u56 56) u106 106) u120 120),Z459,Z459⟩,⟨(R u93 Z1493 93),Z6436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2587 49),Z3877⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z6618,Z1729,Z1729⟩,Z3012,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4838,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,Z6080,Z1099,Z1099⟩,⟨Z2048,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2048,Z2048⟩,Z3451⟩,⟨⟨Z287,Z5209,Z287,Z287⟩,⟨Z1394,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1394,Z1394⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7641 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3710⟩,⟨⟨(R Z533 u12 12),(R Z5459 u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6478 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2628,Z4016⟩,⟨⟨Z930,(R (R (R Z5785 u56 56) u100 100) u120 120),Z930,Z930⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6694,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u124 (R u108 Z3084 108) 124),(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6124 u88 88),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2205,(R (R Z7444 u16 16) u80 80),Z2205,Z2205⟩,Z3500⟩,⟨⟨Z328,(R (R Z5264 u56 56) u120 120),Z328,Z328⟩,⟨Z1441,(R (R Z6336 u16 16) u80 80),Z1441,Z1441⟩,(R u113 Z2514 113),Z3762⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5589,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1582 93),Z6534,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u62 Z2742 62),Z4203⟩,⟨⟨(R u87 Z980 87),Z5930,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6932 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u62 Z3175 62),(R (R (R Z4576 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4720 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1007,Z6006,Z1007,Z1007⟩,⟨Z1971,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1971,Z1971⟩,Z3318⟩,⟨⟨(R u76 Z178 76),(R (R Z5098 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1304,Z6198,Z1304,Z1304⟩,⟨(R u109 Z2328 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3613⟩,⟨⟨Z383,(R Z5342 u100 100),Z383,Z383⟩,⟨(R u29 Z1474 29),(R Z6404 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2553 113),Z3823⟩,⟨⟨(R Z748 u16 16),(R (R Z5649 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6584,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2921 113),Z4317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,Z6046,Z1039,Z1039⟩,⟨(R u39 Z1999 39),(R (R Z7405 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3359⟩,⟨⟨Z264,(R Z5177 u106 106),Z264,Z264⟩,⟨Z1357,Z6256,Z1357,Z1357⟩,⟨(R u45 Z2385 45),Z7517,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3651⟩,⟨⟨Z478,Z5431,Z478,Z478⟩,⟨(R u93 Z1497 93),Z6444,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2591 49),Z3881⟩,⟨⟨Z894,(R Z5720 u112 112),Z894,Z894⟩,⟨Z1736,Z6654,Z1736,Z1736⟩,(R u124 Z3029 124),Z4422⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4845 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z6088,Z1111,Z1111⟩,⟨(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120)⟩,Z3460⟩,⟨⟨Z291,(R (R Z5218 u56 56) u120 120),Z291,Z291⟩,⟨Z1408,(R (R Z6309 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u49 Z2493 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3718⟩,⟨⟨(R u76 Z543 76),(R (R Z5467 u100 100) u107 107),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1529 93),Z6494,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2652 u60 60),(R (R Z4033 u56 56) u120 120)⟩,⟨⟨Z934,(R (R (R Z5803 u56 56) u107 107) u120 120),Z934,Z934⟩,⟨Z1819,(R (R Z6780 u16 16) u80 80),Z1819,Z1819⟩,(R u124 (R u108 Z3090 108) 124),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4894 u56 56) u112 112) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1200 87),Z6134,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2211 u44 44),(R (R Z7451 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3525⟩,⟨⟨(R u87 Z334 87),(R Z5279 u107 107),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u124 Z1446 124),(R (R Z6344 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5598 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),Z6546,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2770,(R Z4227 u106 106)⟩,⟨⟨Z991,Z5960,Z991,Z991⟩,⟨Z1924,(R (R Z6936 u16 16) u80 80),Z1924,Z1924⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4764 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z6014,Z1018,Z1018⟩,⟨Z1975,(R (R Z7301 u16 16) u80 80),Z1975,Z1975⟩,Z3325⟩,⟨⟨(R Z190 u100 100),(R Z5120 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1322,Z6212,Z1322,Z1322⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3618⟩,⟨⟨(R Z402 u88 88),(R (R Z5359 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1485 93),Z6412,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨(R Z773 u80 80),(R Z5663 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6592,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u62 Z2952 62),Z4326⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4808 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z6058,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u39 Z2032 39),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3378⟩,⟨⟨Z276,(R (R (R Z5183 u56 56) u112 112) u120 120),Z276,Z276⟩,⟨Z1363,Z6276,Z1363,Z1363⟩,⟨(R u45 Z2395 45),(R Z7572 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3675⟩,⟨⟨(R u76 Z496 76),(R Z5436 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1501 29),(R Z6456 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨Z920,(R Z5737 u106 106),Z920,Z920⟩,⟨(R Z1761 u100 100),Z6664,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3038,(R Z4443 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R Z6100 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3467⟩,⟨⟨Z295,(R (R Z5243 u56 56) u120 120),Z295,Z295⟩,⟨Z1413,(R (R Z6316 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u49 Z2505 49),(R Z7704 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3733⟩,⟨⟨(R Z564 u107 107),(R (R Z5477 u56 56) u120 120),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1554 29),Z6502,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2677 u100 100) u120 120),Z4144⟩,⟨⟨(R Z959 u23 23),(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1825,(R (R Z6784 u16 16) u80 80),Z1825,Z1825⟩,(R u124 (R u108 Z3095 108) 124),(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5060,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1218,Z6148,Z1218,Z1218⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7458 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3547⟩,⟨⟨Z353,(R (R (R Z5294 u56 56) u106 106) u120 120),Z353,Z353⟩,⟨Z1450,(R Z6354 u88 88),Z1450,Z1450⟩,(R u49 Z2524 49),Z3774⟩,⟨⟨Z671,(R (R Z5610 u100 100) u106 106),Z671,Z671⟩,⟨Z1606,Z6554,Z1606,Z1606⟩,(R Z2783 u120 120),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z995,Z5974,Z995,Z995⟩,⟨Z1936,(R (R Z6944 u16 16) u80 80),Z1936,Z1936⟩,Z3229,(R (R Z4656 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z6028 u64 64),Z1025,Z1025⟩,⟨(R u39 Z1984 39),(R Z7341 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3333⟩,⟨⟨(R u65 Z221 65),(R (R Z5134 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,(R Z6232 u64 64),Z1342,Z1342⟩,⟨(R u45 Z2336 45),Z7495,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3633⟩,⟨⟨(R u1 Z420 1),(R (R Z5375 u100 100) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),Z6426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2577 49),Z3873⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5679,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z2987 124),Z4333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z6066,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z2039 39),(R (R Z7415 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3399⟩,⟨⟨Z283,(R Z5201 u106 106),Z283,Z283⟩,⟨Z1376,(R (R Z6294 u16 16) u80 80),Z1376,Z1376⟩,⟨(R u109 Z2424 109),(R Z7622 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3682⟩,⟨⟨(R Z510 u106 106),(R Z5447 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1505 29),(R Z6470 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2615 113),Z4002⟩,⟨⟨Z924,(R (R Z5754 u100 100) u106 106),Z924,Z924⟩,⟨(R u39 Z1782 39),Z6676,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u124 Z3080 124),(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4867 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z6114,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2157 u44 44),(R (R Z7438 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3493⟩,⟨⟨Z299,(R Z5253 u112 112),Z299,Z299⟩,⟨Z1424,(R (R Z6328 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u113 Z2510 113),Z7742,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩,⟨⟨(R u76 Z605 76),(R (R Z5494 u107 107) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1566 29),Z6520,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2708 113),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R u87 Z968 87),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1834,Z6840,Z1834,Z1834⟩,(R u124 Z3100 124),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5072,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1255 29),Z6158,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3559⟩,⟨⟨Z360,(R (R (R Z5303 u56 56) u112 112) u120 120),Z360,Z360⟩,⟨(R u124 Z1454 124),Z6366,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨Z714,(R (R Z5621 u56 56) u120 120),Z714,Z714⟩,⟨(R (R Z1630 u16 16) u64 64),Z6562,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2787,Z4265⟩,⟨⟨Z999,(R Z5984 u88 88),Z999,Z999⟩,⟨Z1946,(R (R Z7076 u16 16) u80 80),Z1946,Z1946⟩,Z3245,(R (R (R Z4680 u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1004,Z5994,Z1004,Z1004⟩,⟨Z1963,(R (R Z7194 u16 16) u80 80),Z1963,Z1963⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z167 u12 12),Z5087,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1292 93),(R Z6186 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2324 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3586⟩,⟨⟨(R Z377 u16 16),(R Z5320 u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z6386,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,(R u113 Z2549 113),Z3816⟩,⟨⟨Z722,(R (R Z5638 u107 107) u112 112),Z722,Z722⟩,⟨(R Z1654 u88 88),Z6578,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4297 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4789 u100 100),Z35,Z35⟩,⟨(R Z1036 u88 88),Z6040,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1994 39),(R (R Z7401 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z3352⟩,⟨⟨Z261,(R (R Z5161 u56 56) u120 120),Z261,Z261⟩,⟨Z1354,(R Z6246 u88 88),Z1354,Z1354⟩,⟨(R (R (R Z2381 u106 106) u112 112) u126 126),(R Z7509 u88 88),(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,Z3642⟩,⟨⟨Z466,(R (R (R Z5404 u56 56) u107 107) u120 120),Z466,Z466⟩,⟨(R u93 Z1494 93),Z6438,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2588 49),Z3878⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5704 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z6620,Z1730,Z1730⟩,Z3017,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4839 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z6082,Z1105,Z1105⟩,⟨(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120)⟩,Z3452⟩,⟨⟨Z288,Z5213,Z288,Z288⟩,⟨Z1395,(R (R Z6305 u16 16) u80 80),Z1395,Z1395⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7642 u64 64) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3712⟩,⟨⟨(R Z536 u12 12),(R (R Z5460 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6480 u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R Z2649 u56 56) u60 60),(R Z4023 u106 106)⟩,⟨⟨Z931,(R (R (R Z5798 u56 56) u106 106) u120 120),Z931,Z931⟩,⟨(R (R Z1814 u100 100) u103 103),Z6696,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u124 (R u108 Z3086 108) 124),(R Z4487 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4885 u56 56) u106 106) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6128,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2207,(R (R Z7445 u16 16) u80 80),Z2207,Z2207⟩,Z3501⟩,⟨⟨(R u87 Z329 87),Z5267,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u76 Z1442 76),(R (R Z6337 u16 16) u80 80),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨Z618,(R Z5591 u106 106),Z618,Z618⟩,⟨(R u93 Z1583 93),Z6536,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u62 Z2743 62),(R Z4216 u100 100)⟩,⟨⟨Z986,Z5954,Z986,Z986⟩,⟨(R u109 Z1905 109),(R (R Z6933 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z3176 62),(R Z4588 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,Z6008,Z1008,Z1008⟩,⟨Z1972,(R (R Z7237 u64 64) u88 88),Z1972,Z1972⟩,Z3319⟩,⟨⟨Z179,Z5115,Z179,Z179⟩,⟨Z1307,Z6200,Z1307,Z1307⟩,⟨Z2329,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3614⟩,⟨⟨Z386,(R (R Z5348 u56 56) u120 120),Z386,Z386⟩,⟨(R u29 Z1475 29),Z6406,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨Z750,(R Z5656 u106 106),Z750,Z750⟩,⟨(R (R Z1658 u80 80) u88 88),Z6586,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2934 113),Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4803 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z6050,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z2001 39),(R (R Z7406 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3372⟩,⟨⟨Z267,(R (R Z5178 u107 107) u112 112),Z267,Z267⟩,⟨Z1358,Z6260,Z1358,Z1358⟩,⟨(R u45 Z2386 45),Z7552,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3671⟩,⟨⟨(R Z483 u12 12),Z5432,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1498 93),(R Z6450 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2602 113),Z3882⟩,⟨⟨Z905,(R (R Z5721 u56 56) u120 120),Z905,Z905⟩,⟨Z1737,Z6656,Z1737,Z1737⟩,(R u124 Z3030 124),Z4427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4848,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z6090,Z1114,Z1114⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3462⟩,⟨⟨Z292,(R Z5237 u100 100),Z292,Z292⟩,⟨Z1409,(R (R Z6310 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u49 Z2495 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3719⟩,⟨⟨(R u76 Z544 76),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1531 93),Z6496,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2653 u56 56) u60 60),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z936,(R (R (R Z5807 u56 56) u112 112) u120 120),Z936,Z936⟩,⟨Z1821,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1821,Z1821⟩,(R u124 (R u108 Z3092 108) 124),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4897 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1212,Z6136,Z1212,Z1212⟩,⟨(R Z2212 u44 44),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3531⟩,⟨⟨(R u87 Z340 87),(R Z5280 u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u76 Z1447 76),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2521 113),Z3769⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5599,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6548,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,Z2779,(R Z4235 u112 112)⟩,⟨⟨Z992,Z5968,Z992,Z992⟩,⟨Z1925,(R (R Z6938 u16 16) u80 80),Z1925,Z1925⟩,(R u62 (R Z3183 u61 61) 62),(R (R Z4650 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z6016,Z1019,Z1019⟩,⟨Z1976,(R (R Z7305 u16 16) u80 80),Z1976,Z1976⟩,Z3326⟩,⟨⟨(R u1 Z195 1),(R (R Z5123 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,Z6216,Z1323,Z1323⟩,⟨(R u45 Z2333 45),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3619⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5362,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1486 93),Z6414,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨(R Z774 u80 80),(R Z5673 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u62 Z2965 62),Z4327⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4809 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z6060,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2034 39),(R (R Z7412 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3382⟩,⟨⟨Z277,(R (R Z5189 u56 56) u120 120),Z277,Z277⟩,⟨Z1368,Z6280,Z1368,Z1368⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7576 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3677⟩,⟨⟨(R u76 Z497 76),(R Z5437 u107 107),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1502 29),(R Z6458 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2612 113),Z3984⟩,⟨⟨Z921,(R (R (R Z5739 u56 56) u107 107) u120 120),Z921,Z921⟩,⟨(R (R Z1762 u100 100) u106 106),Z6668,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3043,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4859 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z6106,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2145,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2145,Z2145⟩,Z3488⟩,⟨⟨Z296,Z5247,Z296,Z296⟩,⟨Z1414,(R (R Z6318 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u113 Z2506 113),(R Z7711 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩,⟨⟨(R u76 Z593 76),(R (R Z5488 u106 106) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),Z6510,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2682 49),(R Z4164 u106 106)⟩,⟨⟨Z960,(R (R Z5842 u106 106) u107 107),Z960,Z960⟩,⟨Z1828,(R (R Z6787 u16 16) u80 80),Z1828,Z1828⟩,(R u124 Z3096 124),(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5066 u106 106),Z139,Z139⟩,⟨(R (R Z1224 u23 23) u56 56),Z6152,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 Z2313 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3550⟩,⟨⟨Z354,(R (R Z5298 u107 107) u112 112),Z354,Z354⟩,⟨(R u76 Z1451 76),(R Z6356 u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u49 Z2525 49),Z3793⟩,⟨⟨(R Z694 u16 16),(R Z5616 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1627 u16 16),Z6556,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R (R Z2784 u120 120) u126 126),Z4254⟩,⟨⟨Z996,Z5978,Z996,Z996⟩,⟨Z1937,Z6956,Z1937,Z1937⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4660 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,Z6030,Z1029,Z1029⟩,⟨(R u39 Z1987 39),(R (R Z7342 u64 64) u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3335⟩,⟨⟨(R u65 Z227 65),(R Z5141 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R (R Z6236 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7500 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3635⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5378 u56 56) u100 100) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z6428,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2578 49),Z3874⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6608,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2997 u106 106) u126 126),Z4334⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4831 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z6068,Z1095,Z1095⟩,⟨Z2041,(R (R Z7417 u16 16) u80 80),Z2041,Z2041⟩,Z3417⟩,⟨⟨Z284,(R Z5202 u107 107),Z284,Z284⟩,⟨Z1380,(R (R Z6298 u16 16) u80 80),Z1380,Z1380⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7635 u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3684⟩,⟨⟨Z512,(R Z5449 u112 112),Z512,Z512⟩,⟨(R u29 Z1506 29),(R Z6472 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2616 113),(R Z4010 u100 100)⟩,⟨⟨Z925,(R (R (R Z5757 u56 56) u100 100) u120 120),Z925,Z925⟩,⟨(R u39 Z1783 39),Z6680,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u124 (R u108 Z3081 108) 124),(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4869 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1190 87),Z6118,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2158 u44 44),(R (R Z7439 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3495⟩,⟨⟨Z300,(R (R Z5254 u56 56) u120 120),Z300,Z300⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z6330 u16 16) u80 80),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u113 Z2511 113),Z7770,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z5495 u56 56) u107 107) u120 120),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1569 29),Z6524,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2713 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u87 Z969 87),(R (R Z5856 u107 107) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1837,Z6848,Z1837,Z1837⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5073,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1278,Z6162,Z1278,Z1278⟩,⟨(R u109 Z2318 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩,⟨⟨Z363,(R (R Z5309 u56 56) u120 120),Z363,Z363⟩,⟨(R u124 (R u76 Z1455 76) 124),Z6368,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u49 Z2529 49),Z3800⟩,⟨⟨(R Z718 u80 80),Z5624,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6564,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u39 Z2804 39),Z4270⟩,⟨⟨Z1000,Z5986,Z1000,Z1000⟩,⟨Z1948,(R (R Z7080 u16 16) u80 80),Z1948,Z1948⟩,Z3259,(R Z4692 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4707 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,Z5996,Z1005,Z1005⟩,⟨Z1966,(R (R Z7196 u16 16) u80 80),Z1966,Z1966⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨(R u76 Z172 76),Z5089,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1293 93),Z6194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3589⟩,⟨⟨(R Z379 u16 16),(R Z5322 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1468 29),Z6394,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2551 113),Z3817⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5639 u56 56) u107 107) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1655 u80 80),Z6580,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2893,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4792 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1995 39),(R (R Z7402 u16 16) u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3353⟩,⟨⟨Z262,(R (R Z5172 u106 106) u107 107),Z262,Z262⟩,⟨Z1355,(R Z6248 u88 88),Z1355,Z1355⟩,⟨(R u45 Z2383 45),(R (R Z7511 u64 64) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩,⟨⟨Z469,(R (R (R Z5408 u56 56) u112 112) u120 120),Z469,Z469⟩,⟨(R u93 Z1495 93),Z6440,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2589 49),Z3879⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z6622,Z1733,Z1733⟩,Z3018,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4842 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z6084,Z1107,Z1107⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3456⟩,⟨⟨Z289,(R Z5215 u106 106),Z289,Z289⟩,⟨Z1396,(R (R Z6306 u16 16) u80 80),Z1396,Z1396⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7651 u64 64) u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3715⟩,⟨⟨(R u76 Z539 76),(R Z5464 u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),(R Z6484 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2650 u56 56) u60 60),(R Z4031 u112 112)⟩,⟨⟨Z932,(R Z5801 u106 106),Z932,Z932⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6708 u64 64),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u124 (R u108 Z3088 108) 124),(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4888 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6130,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2209,(R (R Z7447 u16 16) u80 80),Z2209,Z2209⟩,Z3505⟩,⟨⟨Z331,(R (R (R Z5273 u56 56) u100 100) u120 120),Z331,Z331⟩,⟨(R u124 Z1443 124),(R (R Z6341 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2517 113),Z3764⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5594 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6538,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R u62 Z2754 62),Z4219⟩,⟨⟨Z989,Z5956,Z989,Z989⟩,⟨(R u109 Z1906 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4595 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4755,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z6010,Z1009,Z1009⟩,⟨Z1973,(R (R Z7297 u16 16) u80 80),Z1973,Z1973⟩,Z3320⟩,⟨⟨(R u76 Z181 76),Z5116,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1310,Z6202,Z1310,Z1310⟩,⟨(R u45 Z2330 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩,⟨⟨Z392,(R Z5353 u100 100),Z392,Z392⟩,⟨(R (R u29 Z1483 29) u61 61),Z6408,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2555 113),Z3847⟩,⟨⟨(R Z771 u80 80),(R Z5657 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2942,Z4319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4804,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),Z6052,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2030,(R (R Z7409 u16 16) u80 80),Z2030,Z2030⟩,Z3373⟩,⟨⟨Z270,(R (R (R Z5179 u56 56) u107 107) u120 120),Z270,Z270⟩,⟨Z1359,Z6270,Z1359,Z1359⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7556 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3672⟩,⟨⟨(R u76 Z486 76),(R Z5433 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1499 93),(R Z6452 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2603 113),Z3883⟩,⟨⟨Z906,Z5724,Z906,Z906⟩,⟨(R (R Z1759 u100 100) u106 106),Z6658,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u124 Z3032 124),(R Z4432 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4852 u106 106),Z88,Z88⟩,⟨Z1119,Z6092,Z1119,Z1119⟩,⟨(R u45 Z2084 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3464⟩,⟨⟨Z293,Z5238,Z293,Z293⟩,⟨Z1410,(R (R Z6312 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u49 Z2496 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3721⟩,⟨⟨(R u76 Z546 76),(R Z5474 u106 106),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1532 93),Z6498,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2654 u56 56) u60 60),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R Z957 u23 23),(R (R Z5813 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1822,(R (R Z6782 u16 16) u80 80),Z1822,Z1822⟩,(R u124 Z3093 124),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4900 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1213,Z6138,Z1213,Z1213⟩,⟨(R u45 Z2297 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3545⟩,⟨⟨(R u87 Z343 87),(R (R Z5281 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u124 Z1448 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,Z2522,Z3771⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5604 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z6550,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4237 u56 56) u120 120)⟩,⟨⟨Z993,(R (R Z5970 u16 16) u80 80),Z993,Z993⟩,⟨Z1931,(R (R Z6940 u16 16) u80 80),Z1931,Z1931⟩,Z3211,(R (R Z4654 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z6020,Z1023,Z1023⟩,⟨(R u39 Z1978 39),(R Z7320 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z3328⟩,⟨⟨(R u1 Z200 1),Z5126,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1327,Z6222,Z1327,Z1327⟩,⟨(R u45 Z2334 45),(R Z7489 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5369 u56 56) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1487 93),Z6416,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2575,Z3866⟩,⟨⟨Z776,(R Z5675 u112 112),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6598 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2970 u60 60),(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z6062,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2035 39),(R (R Z7413 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3393⟩,⟨⟨Z281,Z5193,Z281,Z281⟩,⟨Z1369,Z6288,Z1369,Z1369⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7577 u64 64) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3679⟩,⟨⟨(R u76 Z499 76),(R (R Z5439 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1503 29),(R Z6460 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2613 113),Z3991⟩,⟨⟨Z922,(R (R (R Z5743 u56 56) u112 112) u120 120),Z922,Z922⟩,⟨Z1765,(R Z6672 u64 64),Z1765,Z1765⟩,(R Z3051 u107 107),(R Z4451 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4863 u100 100) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z6108,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2146,(R (R Z7434 u16 16) u80 80),Z2146,Z2146⟩,Z3489⟩,⟨⟨Z297,(R Z5251 u106 106),Z297,Z297⟩,⟨Z1415,(R (R Z6320 u16 16) u80 80),Z1415,Z1415⟩,⟨(R u113 Z2507 113),Z7718,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3737⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1557 29),Z6512,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2687 49),(R Z4168 u107 107)⟩,⟨⟨(R Z962 u23 23),(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1830,(R (R Z6791 u16 16) u80 80),Z1830,Z1830⟩,(R u124 (R u108 Z3097 108) 124),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5068 u112 112),Z141,Z141⟩,⟨(R (R Z1225 u23 23) u56 56),Z6154,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 Z2315 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3551⟩,⟨⟨Z356,(R (R (R Z5299 u56 56) u107 107) u120 120),Z356,Z356⟩,⟨(R u124 Z1452 124),Z6358,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2526 49),Z3794⟩,⟨⟨(R Z695 u16 16),(R Z5618 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1628 u64 64),Z6558,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R Z2785 u126 126),Z4256⟩,⟨⟨Z997,Z5980,Z997,Z997⟩,⟨Z1940,(R Z6979 u88 88),Z1940,Z1940⟩,(R (R Z3234 u61 61) u64 64),(R Z4671 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4777 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1030,Z6032,Z1030,Z1030⟩,⟨(R u39 Z1989 39),(R (R Z7398 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3337⟩,⟨⟨Z244,(R (R Z5144 u56 56) u120 120),Z244,Z244⟩,⟨Z1348,Z6238,Z1348,Z1348⟩,⟨(R u45 Z2338 45),(R Z7501 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3637⟩,⟨⟨(R u65 Z446 65),(R Z5381 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z6430,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5693 u107 107) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z6612,Z1712,Z1712⟩,Z2999,Z4336⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4834 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,Z6070,Z1096,Z1096⟩,⟨Z2043,(R (R Z7418 u16 16) u80 80),Z2043,Z2043⟩,Z3424⟩,⟨⟨Z285,(R Z5203 u112 112),Z285,Z285⟩,⟨Z1383,(R (R Z6300 u16 16) u80 80),Z1383,Z1383⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7637 u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3707⟩,⟨⟨Z525,(R (R Z5450 u56 56) u120 120),Z525,Z525⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6474 u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2617 113),(R Z4012 u100 100)⟩,⟨⟨Z926,(R (R (R (R Z5775 u56 56) u100 100) u107 107) u120 120),Z926,Z926⟩,⟨Z1789,(R Z6688 u64 64),Z1789,Z1789⟩,(R u124 Z3082 124),(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4871 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u87 Z1193 87),Z6120,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2159 u44 44),(R (R Z7442 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3496⟩,⟨⟨(R u39 Z309 39),Z5257,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z6332 u16 16) u80 80),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1580 93),Z6528,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2731,Z4188⟩,⟨⟨Z970,(R (R (R Z5859 u56 56) u107 107) u120 120),Z970,Z970⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6857,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4568 u100 100) u107 107)⟩⟩,⟨⟨⟨Z164,(R Z5078 u100 100),Z164,Z164⟩,⟨(R u93 Z1281 93),Z6164,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3575⟩,⟨⟨Z365,Z5314,Z365,Z365⟩,⟨(R u76 Z1456 76),Z6378,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u49 Z2530 49),Z3810⟩,⟨⟨(R Z719 u80 80),(R (R Z5632 u106 106) u107 107),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6566 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R (R Z2809 u23 23) u56 56),(R Z4276 u100 100)⟩,⟨⟨Z1001,Z5988,Z1001,Z1001⟩,⟨Z1949,Z7137,Z1949,Z1949⟩,Z3260,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21575 ok21575)
