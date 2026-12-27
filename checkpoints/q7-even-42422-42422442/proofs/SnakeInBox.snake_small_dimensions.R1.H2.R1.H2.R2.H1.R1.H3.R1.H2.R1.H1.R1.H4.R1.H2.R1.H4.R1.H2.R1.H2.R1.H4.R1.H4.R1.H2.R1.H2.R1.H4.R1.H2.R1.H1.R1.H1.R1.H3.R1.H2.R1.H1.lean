import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 140750776631366) (lf 57349)) (node (lf 95119232770189) (lf 7822230214356251344912) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 7379562420672666271798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 1098955282677071880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 85221546491912) (lf 5704933395) (lf 5704933395)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 12080930868) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 131955757547606) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 16845766676) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 134148203872276) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 17248559281) (lf 7822320299542938452008) (lf 17248559281) (lf 17248559281)) (node (lf 1990887) (lf 16845766766) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1062946280223637542) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3506497) (lf 1108019656671526992) (lf 1335435)) (node (lf 61026049810471) (lf 7822320286348798918672) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 7896107289032050409536) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 91265370996744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 3539313) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 138550143057966) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 138001863180296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 76971720179724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 14362001443) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 7822194193255813709854) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 747687708499165220) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 5906235414) (lf 2056435) (lf 2056435))) (node (node (lf 8486322021408760414342) (lf 1008923975214694486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 9297969755648862617644) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 107763951403076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 92369580261406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 7822338331533634011208) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 1062957271447273480) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16577388723) (lf 117659958689846) (lf 16577388723) (lf 16577388723)) (node (lf 103367511432038939215151126) (lf 698136016963354636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 738668409583337486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1581215) (lf 864780749256523806) (lf 1581215) (lf 1581215)) (node (lf 8523341879) (lf 8265042151815214858270) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 96768164585510) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 1062946280089419812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637749927) (lf 123154966773776) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 10402594896) (lf 7047274567) (lf 7047274567)) (node (lf 3211543) (lf 129754184122456) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833297) (lf 98967321215016) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 8265105227498765598796) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 17180590088) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565331554472) (lf 123158724870216) (lf 105565331554472) (lf 105565331554472)) (node (lf 5973385289) (lf 747682759824424974) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 140747018534926) (lf 8523800631) (lf 8523800631))) (node (node (lf 29140078370853) (lf 1144008874291871788) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 8264916056523206393896) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 1130537658029604902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002305) (lf 1107975676206120996) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745452171) (lf 8264898028930557345808) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 9371846805035894243374) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161895) (lf 1062977065811017832) (lf 7584161895) (lf 7584161895)) (node (lf 3227943) (lf 107758045757508) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3506487) (lf 129749620555856) (lf 286739)) (node (lf 130304007577765) (lf 7379517363785671557136) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490503876) (lf 9298023804341949300790) (lf 13490503876) (lf 13490503876)) (node (lf 15906726091) (lf 1107963581577674760) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582155) (lf 3195245) (lf 24740152582155) (lf 24740152582155)) (node (lf 16308953267) (lf 131952938975276) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 10402037768) (lf 16309215443) (lf 16309215443)) (node (lf 140753663525096) (lf 1153012773467504652) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1243022085866012676) (lf 12885426211) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2056383) (lf 138553498501216) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 135250333057044) (lf 2056415) (lf 2056415)) (node (lf 7852597337) (lf 96768029392918) (lf 7852597337) (lf 7852597337))) (node (node (lf 56628540203047) (lf 1135012670153392192) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 9371846801737359360040) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 138005219508342) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1153029267886997542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3195205) (lf 140753058463832) (lf 1089541)) (node (lf 11142328850567594852390) (lf 9371846788543219826704) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 108863462883336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918813498284261508) (lf 3375481) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319574692) (lf 109963242962996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120960574963908) (lf 10402594824) (lf 120960574963908) (lf 120960574963908)) (node (lf 9224480056519836713138) (lf 1044912086343942156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 15033720928) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 8264925058224903012382) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 17180524566) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241189) (lf 1144046255204073539) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 8265006130714777223212) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 140754334285892) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 108863463030854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3539277) (lf 1105927) (lf 1105927)) (node (lf 132503030849709) (lf 100066161770526) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097464460) (lf 9371864833728054919240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 1044943972181000200) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 139650191573046) (lf 135801968418983) (lf 135801968418983)) (node (lf 122060220809414) (lf 96767426265100) (lf 122060220809414) (lf 122060220809414)) (node (lf 139104664330421) (lf 96766553423886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1843393) (lf 1144003926154002462) (lf 1843393) (lf 1843393)) (node (lf 12953575607) (lf 9298077834343338311710) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1130511269750145062) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544365527102) (lf 140749300858916) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815465) (lf 6420178585559972954128) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 8264961095818015064110) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 129752774836304) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 17181311064) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 40133315338245) (lf 40133315338245)) (node (lf 132504104607889) (lf 112161460944936) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418129) (lf 9371954907919625748556) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291503) (lf 140753058463752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499739) (lf 116561923440716) (lf 499739) (lf 499739)) (node (lf 761931) (lf 1130511268139532302) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 96768029392916) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 1080959579020197934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21475369022) (lf 8264925063722461151272) (lf 21475369022) (lf 21475369022)) (node (lf 17248821471) (lf 138001864065092) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686305) (lf 1098968476817227812) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 9298167915131978907694) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161833) (lf 1130537662458789992) (lf 7584161833) (lf 7584161833)) (node (lf 3457321) (lf 1044942872669519940) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 17180590160) (lf 1204357)) (node (lf 130303739076749) (lf 9371765723749927010320) (lf 130303739076749) (lf 130303739076749)) (node (lf 15570903236) (lf 8265060179407863906358) (lf 15570903236) (lf 15570903236)) (node (lf 62129722712141) (lf 127550328324104) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42332338626565) (lf 3211631) (lf 42332338626565) (lf 42332338626565)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 137999715434504) (lf 1744981) (lf 1744981)) (node (lf 140753663492272) (lf 96766419206156) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 139654889193596) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 11811381270) (lf 1728667) (lf 1728667)) (node (lf 206715971502168) (lf 1044926379994693654) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 100617059377319) (lf 954873077803057219) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 9298113868637915480104) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 891820488761327684) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 1044926379995103270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 140753863868504) (lf 4630585349)) (node (lf 105015240155303) (lf 9298077826646756917264) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 9298077853035035983936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 129754184122376) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633258007) (lf 123157382692916) (lf 65424633258007) (lf 65424633258007)) (node (lf 134155184283844) (lf 129752774836232) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727329415221) (lf 140746884317196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551816850382935736334) (lf 16107044931) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1135012671898681516) (lf 9297969747952281223198) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353229) (lf 1130531060825522212) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719069) (lf 747687703466000420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1333122667058085924) (lf 95667175669776) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8412670172896167502018) (lf 8265060173910305767468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1044943975603830854) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 11811881040) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783057) (lf 116558836432926) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966907023) (lf 8855446071655795523656) (lf 14966907023) (lf 14966907023)) (node (lf 139104127393965) (lf 127550328799240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 3539327) (lf 10671480971) (lf 10671480971)) (node (lf 1499317) (lf 117660629778496) (lf 1499317) (lf 1499317)) (node (lf 1108007568553951430) (lf 85221547114508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041812513849524) (lf 140749300678670) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 319523) (lf 1080956280485314600) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9371900839435329765406) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 91269867700262) (lf 2089183) (lf 2089183)) (node (lf 141304358756543) (lf 891802891542118436) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3020251147) (lf 7526983229984559317008) (lf 3020251147) (lf 3020251147)) (node (lf 15503777927) (lf 7822284274044454305838) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 127553751547992) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 129754184138860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8855301943827497287824) (lf 131952670539816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 62128917192721) (lf 9372026969911710318676) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 792711609138135052) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 10603749406) (lf 9731956877) (lf 9731956877)) (node (lf 516123) (lf 138552156323916) (lf 516123) (lf 516123)) (node (lf 1007711) (lf 1130531059349127182) (lf 1007711) (lf 1007711)) (node (lf 140204310323415) (lf 11811880980) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413499013) (lf 1080962874132160564) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575601) (lf 7822239234749645635624) (lf 12953575601) (lf 12953575601)) (node (lf 827459) (lf 16845766736) (lf 827459) (lf 827459)) (node (lf 1157564759124345056) (lf 9076843009546522525732) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 11068316684945203691532) (lf 9371720687753653223440) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 9298023803242437673012) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 138004547879020) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440941) (lf 1153051260133146692) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 140753058463824) (lf 1204359)) (node (lf 8707709976289488486540) (lf 8855301925681393827856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 9298167919530025418806) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 1098968476816801800) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 95117487743115) (lf 3375473) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950764785700) (lf 116559910174766) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327403610133) (lf 11812429832) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 140749300662284) (lf 7986896947) (lf 7986896947))) (node (node (lf 10256777031044682629126) (lf 13691805772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 8855193846986918133790) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 127553751547926) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 11812061206) (lf 1007731) (lf 1007731))) (node (node (lf 127005875364007) (lf 1080976071694614604) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 7822203208151649861676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 138001863344196) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1153049059096592422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 1153055660595642472) (lf 2483200005)) (node (lf 855780697969082534) (lf 9371900831738748370960) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 130305886871749) (lf 9298122889031309770816) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 891820483057057800) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25839664226311) (lf 3391869) (lf 25839664226311) (lf 25839664226311)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254295) (lf 138005084798984) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 9076897039547911536652) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819095695) (lf 17046683715) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 7896071241543333707806) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1130537657895387172) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131228) (lf 882802294994272292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342766245) (lf 109960827043856) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 9298122878036193493036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 138001997742150) (lf 15369543845) (lf 15369543845)) (node (lf 3195157) (lf 134152230699088) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 97318390276241) (lf 138549069316126) (lf 97318390276241) (lf 97318390276241)) (node (lf 14899822734) (lf 9372026963314640552008) (lf 14899822734) (lf 14899822734)) (node (lf 9298240007368015970476) (lf 17180524552) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222791) (lf 13087408144) (lf 11745222791) (lf 11745222791)) (node (lf 12953493673) (lf 139650862661696) (lf 12953493673) (lf 12953493673)) (node (lf 6510288983) (lf 1130533258238197772) (lf 6510288983) (lf 6510288983)) (node (lf 8523800691) (lf 1107963581578215438) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368227) (lf 810742501865848876) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9371954882630858309662) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 1062940781927301158) (lf 53332690018385) (lf 53332690018385)) (node (lf 1153061709118423230) (lf 1044925280483409956) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 90068884478223274941366282) (lf 6715371526736136437776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 9371810776238875213870) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 138005084799064) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 140753864360052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 3557187603) (lf 98967589650476) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078755344) (lf 9298240000213807661152) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129722695761) (lf 96766418665484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96766755192972) (lf 11544059948) (lf 96766755192972) (lf 96766755192972)) (node (lf 1564861) (lf 131955623329876) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 91269867290644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 5906235412) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 7896071247040891846696) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925349) (lf 138004279984232) (lf 1925349) (lf 1925349)) (node (lf 1157564758318907584) (lf 882802295128490022) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11068532865973856010252) (lf 8264925050528321617936) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 96766418583560) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359023) (lf 1107994367903793222) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 1153049061244076102) (lf 155653)) (node (lf 130303739125925) (lf 9297969740255699828752) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 7822284278442500816950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110232232) (lf 1107962482066030600) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 137998104625160) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 1153011673955860492) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 115460667555987) (lf 12080144436) (lf 115460667555987) (lf 115460667555987)) (node (lf 1564851) (lf 138552827412566) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 10402594836) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 135247849717780) (lf 7986913385) (lf 7986913385))) (node (node (lf 30239724216359) (lf 1008911880586788928) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7896107275837910876200) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 134152231018612) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1098975077242667046) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3522881) (lf 140753863868496) (lf 1597579)) (node (lf 61026049810447) (lf 7896107262643771342864) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921925) (lf 8265042170506912530496) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429645) (lf 1098969576328445960) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058213) (lf 139649654702126) (lf 12685058213) (lf 12685058213)) (node (lf 134704470319301) (lf 138001997414408) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 1044912086343876620) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 14362632278) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 8264916051025648255006) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1130494776941264932) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 127550328799254) (lf 2056427) (lf 2056427))) (node (node (lf 8486322024707295297670) (lf 1080981565829988419) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 7527091331768779194412) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 138001863524420) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 1098986073030033476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 97318524526761) (lf 94568603549726) (lf 97318524526761) (lf 97318524526761)) (node (lf 1062970472097464516) (lf 8265060189303468556360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823917) (lf 140750642249736) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292327) (lf 123157516910646) (lf 12819292327) (lf 12819292327)) (node (lf 135804116164807) (lf 85221546557452) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 1153011674090078222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843359) (lf 1008895937332641822) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 9298059819944828796958) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 96768164323366) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 96768029999140) (lf 2089087) (lf 2089087))) (node (node (lf 11879653541) (lf 131951059927056) (lf 11879653541) (lf 11879653541)) (node (lf 14430052551) (lf 8264952088618760306734) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 16845045840) (lf 7047274535) (lf 7047274535)) (node (lf 3277079) (lf 11812061272) (lf 3277079) (lf 3277079)))) (node (node (node (lf 108862792384647) (lf 3539291) (lf 108862792384647) (lf 108862792384647)) (node (lf 106114751733905) (lf 100066832859176) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388905489) (lf 8855401037858544992332) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897071) (lf 1062977062656868360) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 44531361898509) (lf 900799095143686160) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 131954818023496) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 96767426281486) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 1153051256509267982) (lf 7986667575) (lf 7986667575))) (node (node (lf 29140078338053) (lf 864786796906020910) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 9371720700947792756776) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 1130538757541249062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358904033) (lf 140748494864420) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15772016811) (lf 9371702673355143708688) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 7822338317239982850094) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161893) (lf 1130533264412213352) (lf 7584161893) (lf 7584161893)) (node (lf 3260711) (lf 1044942872669454404) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 7382696016) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 7527091316375616405520) (lf 103915728511117) (lf 103915728511117)) (node (lf 127556839325892) (lf 7527172402059630149686) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726059) (lf 140747017928712) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626571) (lf 3244397) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308920467) (lf 138550008840236) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 10402054152) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597586608) (lf 882802293383659532) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1243039678052057092) (lf 12886237248) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466539) (lf 139653010145376) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 17181925396) (lf 1826971) (lf 1826971)) (node (lf 206716105818216) (lf 90165322481686) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88859811084653856798556166) (lf 1144019869408149568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 8265060171711282511912) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 17181311131) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 91265371340838) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1099008059235991640) (lf 872488965)) (node (lf 11142328850567594852366) (lf 7822338300747308433424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 7896125303430559924288) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 11811815432) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 134155184283858) (lf 16845045768) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 1062926485121859596) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 90170356006948) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 140753058463766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241161) (lf 86871082516496) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 138001997496390) (lf 15638241477) (lf 15638241477)) (node (lf 3244303) (lf 1044943977013116998) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783081) (lf 105563719991326) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854107422429315212) (lf 7896161336625625464904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 1062958370958917640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671497359) (lf 3441023) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322663) (lf 109964048269376) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145746) (lf 138000521592844) (lf 135254830145746) (lf 135254830145746)) (node (lf 134705544077493) (lf 1044931880103510030) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 123158188507280) (lf 819747502097350696) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575599) (lf 7896161313535881281566) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1130512369261789222) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 882795692287361060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1044931881915957412) (lf 6715326490739862650896) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 118210990497927) (lf 9371765740242601426990) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 138005084799056) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 1062977067220303976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 7084346957107568115856) (lf 116559507521576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 62128917192777) (lf 9298122900026426048596) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 140753326931976) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1225023080250851340) (lf 1080953530431176720) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1007677) (lf 117661435084876) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 85221681266702) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 90165322481684) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044026257412) (lf 1144009973803499566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 21475369020) (lf 7822230227550390878248) (lf 21475369020) (lf 21475369020)) (node (lf 17248821469) (lf 108863463579718) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 1107975676206186532) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 59926403964965) (lf 7527046280379342618640) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 9371954891426951331886) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 1108013062084804712) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 1062957271447437380) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1062977062656868432) (lf 1335429)) (node (lf 6936768500368374268044) (lf 7379562399781945344016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 7896161326730020814902) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 96768029392904) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217707533) (lf 3244399) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 105564793733166) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369429) (lf 91269867290632) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011597586608) (lf 1044931879969292300) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 47832446984211) (lf 13423370312) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056347) (lf 6715371534432717832222) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 11812429846) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 11811815446) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 963880284506996808) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 8855446054063609479208) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 3457285) (lf 140748629147686) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 140753998102616) (lf 1409392645)) (node (lf 97318524477583) (lf 9371864802941729341456) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 7896161332227578953792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 134152230699016) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 131953475846196) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 138004547862536) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 9003056020057410568204) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613777399830) (lf 16912769148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 1062939682415673380) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224719037) (lf 747687704002871332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1333122667058085896) (lf 98965710602256) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7822338331541218279556) (lf 9371864818334892130348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 127555160834128) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1543626759) (lf 1543626759)) (node (lf 132504104607919) (lf 117658348077086) (lf 132504104607919) (lf 132504104607919)) (node (lf 14899822790) (lf 9298167929425630068808) (lf 14899822790) (lf 14899822790)) (node (lf 9298240007368016167116) (lf 129749620490248) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222795) (lf 105564055560256) (lf 11745222795) (lf 11745222795)) (node (lf 12953510057) (lf 123158187999296) (lf 12953510057) (lf 12953510057)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 1153029266276384782) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 1134999476013858856) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 9298122870339612098590) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 137999850078246) (lf 1826975) (lf 1826975)) (node (lf 1153061709118619870) (lf 891802892078989348) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 7181017131) (lf 7822131135164449013776) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 7896071250339426730030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 138004279394392) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 135251742343278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8855301943827363070096) (lf 138549740404776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12396716473473078755400) (lf 9372081013107238862932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 9076437672385918910476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316511015053) (lf 11275624488) (lf 97316511015053) (lf 97316511015053)) (node (lf 1007679) (lf 139651667968076) (lf 1007679) (lf 1007679)) (node (lf 778267) (lf 1062934733740933134) (lf 778267) (lf 778267)) (node (lf 140204310323383) (lf 134152230699028) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 7379562412976084877352) (lf 141300197744817) (lf 141300197744817)) (node (lf 827427) (lf 11812429912) (lf 827427) (lf 827427)) (node (lf 1157564759124345024) (lf 1153049058962374692) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 11068532865973856059428) (lf 6715398548333900709904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 7822320306140008218676) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 140753327054956) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 108857557385286) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1099008059235991632) (lf 1335431)) (node (lf 8707709974640019669132) (lf 9298023783451228373008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 9371954895824997842998) (lf 1925323) (lf 1925323)) (node (lf 62129722662957) (lf 140748494503944) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112709673787531) (lf 3408241) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716799950764785684) (lf 117659421818926) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135043605) (lf 11812167688) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 882782498684698636) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10256777044239291965458) (lf 14227767331) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362575917) (lf 9297915704756752678942) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 129752774836246) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 134152230699030) (lf 1007723) (lf 1007723))) (node (node (lf 6715398561535624495238) (lf 963886874261880867) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 7084360466799689891884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1044942876092203076) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 1153051258119880742) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 1153056760107286632) (lf 4630683653)) (node (lf 792729753094504590) (lf 9371954874934276915216) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 112713566560397) (lf 9298167925027583557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 107757508788232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426781003799) (lf 135250333057032) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329300533) (lf 1153055654421626892) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14966841503) (lf 756694358199435294) (lf 14966841503) (lf 14966841503)) (node (lf 8523358271) (lf 8265006123018195828766) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130538757407031332) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131196) (lf 96768029753380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128104447402149) (lf 112159850332176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1130537660177088582) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277077) (lf 135251742343248) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 4765048839) (lf 4765048839)) (node (lf 132503030833321) (lf 139648580960286) (lf 132503030833321) (lf 132503030833321)) (node (lf 14899789966) (lf 9372081006510169096264) (lf 14899789966) (lf 14899789966)) (node (lf 9298226494919463764140) (lf 127550328864776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 734173610343907344) (lf 11745353871) (lf 11745353871)) (node (lf 1581237) (lf 112163608428616) (lf 1581237) (lf 1581237)) (node (lf 5973401673) (lf 85221547294732) (lf 5973401673) (lf 5973401673)) (node (lf 7986896951) (lf 140747018469390) (lf 7986896951) (lf 7986896951))) (node (node (lf 1400995) (lf 864785697394393132) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 53332555800657) (lf 1130533259983028262) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443547838) (lf 1062939679261327396) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11745468587) (lf 7379454313390888255504) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 138005219033176) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 140753998577782) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 7717953587) (lf 100067101294636) (lf 7717953587) (lf 7717953587)) (node (lf 101553901350691461164236816) (lf 9372081019704308629600) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662171728) (lf 792723703766220812) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 138552693194836) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 11811381268) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 127550328799252) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581233) (lf 8265006128515753967656) (lf 1581233) (lf 1581233)) (node (lf 1990885) (lf 129754184507500) (lf 1990885) (lf 1990885)) (node (lf 1157563658807279808) (lf 96768163971110) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 97318390292645) (lf 9297942718657935556624) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 9371900851529957670964) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 76971182751752) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408175) (lf 140750776565830) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 1153055658313941062) (lf 155655)) (node (lf 130303739125901) (lf 9371756716550672252944) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 7896071254737473241142) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 140746883694600) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 85221680726024) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347121) (lf 792724803277864972) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46732801122323) (lf 12215148598) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564843) (lf 139652339056726) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 127553751547924) (lf 1827027) (lf 1827027)) (node (lf 7986913369) (lf 127550328864788) (lf 7986913369) (lf 7986913369))) (node (node (lf 56628003282983) (lf 1008913531800387648) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 8265042157312772997160) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 138005085290612) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1107982276497424422) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1062977062656868440) (lf 1335443)) (node (lf 61026049777679) (lf 8855337954478412857360) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 9298059838636526469184) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429613) (lf 140748628738056) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835717) (lf 3391859) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220149) (lf 100067638165556) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 10402529288) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 1107962482066587660) (lf 16577880243) (lf 16577880243))) (node (node (lf 221203) (lf 14362001475) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 6715398556030482104350) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 96768030367780) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 129749620490262) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 1135024764781297750) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 8264961094718503436332) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1098986071620747332) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 140750643134532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 95668115193886) (lf 106114751783085) (lf 106114751783085)) (node (lf 990904631520952460) (lf 8855355999663247949896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091597) (lf 108857020432392) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956875) (lf 3359103) (lf 9731956875) (lf 9731956875)) (node (lf 16577454263) (lf 131953610063926) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068487) (lf 137998104690700) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461525) (lf 792724803412082702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1581201) (lf 1080950779504255006) (lf 1581201) (lf 1581201)) (node (lf 8523341871) (lf 7822338308443889827870) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 138000521805862) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 1098975077108449316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128104984289445) (lf 138548129792016) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 7084369475098456277038) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 127553751547984) (lf 7986864231) (lf 7986864231)) (node (lf 3293463) (lf 134152230699096) (lf 3293463) (lf 3293463)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (node (lf 132504104607913) (lf 105564391079976) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192781) (lf 8855446073854818779212) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 1099005860212703240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 918823943845543952) (lf 44531361898505) (lf 44531361898505)) (node (lf 499763) (lf 138551887888456) (lf 499763) (lf 499763)) (node (lf 778333) (lf 138000521609230) (lf 778333) (lf 778333)) (node (lf 69826975260759) (lf 1153055654555844622) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 55528894341157) (lf 918829992434565166) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028284) (lf 7084333443002902364200) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 140754334040102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904001) (lf 1044925280483475492) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15771984011) (lf 6420241635954756255760) (lf 15771984011) (lf 15771984011)) (node (lf 48933166964745) (lf 8265060175009817395246) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258153) (lf 138004279443560) (lf 7047258153) (lf 7047258153)) (node (lf 3309863) (lf 1062957271447371844) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 134148203937872) (lf 1106053)) (node (lf 130304007577741) (lf 7822239221555506102288) (lf 130304007577741) (lf 130304007577741)) (node (lf 127556839325892) (lf 7896107283534492270646) (lf 127556839325892) (lf 127556839325892)) (node (lf 1126029664986939562) (lf 11811323912) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 42334217674763) (lf 3309933) (lf 42334217674763) (lf 42334217674763)) (node (lf 8929043885775664726162) (lf 139649520484396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 16844505096) (lf 16309182611) (lf 16309182611)) (node (lf 132506990739632) (lf 891809492638416908) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10182981059645083369476) (lf 12885450816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 138554572243056) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 91269867290646) (lf 1728715) (lf 1728715)) (node (lf 206716105818200) (lf 1044925280483049494) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 88859811120682653817520134) (lf 918844280247222307) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 17181311099) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1044926379995037734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 140753326932056) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 8265060158517142978576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 8265060184905422045248) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 11811880968) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 918828891648401546) (lf 3424633) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 30239992635415) (lf 116560312827956) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497220) (lf 127553751547912) (lf 134154714497220) (lf 134154714497220)) (node (lf 8389566579) (lf 1098955282677694476) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 7379508364282998194206) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 137999715794980) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 140753326931990) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112224777) (lf 92368640737296) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840311429) (lf 8265042159511796252716) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 108862053744710) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 1098987172541661254) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (node (lf 97318524493969) (lf 109961766567966) (lf 97318524493969) (lf 97318524493969)) (node (lf 1062970472097415308) (lf 8265105225299742343240) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590573) (lf 140750776483848) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974220161190) (lf 112163071557696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135254360342726) (lf 1130511268005314572) (lf 135254360342726) (lf 135254360342726)) (node (lf 1135041812513980628) (lf 1098975075632054286) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1335331) (lf 864783498371137576) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 91269867634726) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 882795692824231972) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1400875) (lf 7084261372214724771856) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 7379562416274619760686) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 17181139024) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 127555160883304) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8855301943827497320616) (lf 117659019165736) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53331750363153) (lf 9371909876321398472788) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567834670) (lf 17180770312) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1225023080250851336) (lf 1134986279256612880) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516147) (lf 123158993305676) (lf 516147) (lf 516147)) (node (lf 761883) (lf 85221681332238) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 96768163627028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95119098552453) (lf 864790095440904244) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581247) (lf 9297969753449839362088) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 138001998282822) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224555201) (lf 140748494929956) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 59926403915789) (lf 8855211853688846254096) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 7822284277342989189172) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 140754334580840) (lf 7047028777) (lf 7047028777)) (node (lf 3375405) (lf 140750642413636) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1099005860212703312) (lf 1597573)) (node (lf 8707709976289488486564) (lf 7527136352371890192400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 8855392018564662329398) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 90165322481672) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217674757) (lf 3285391) (lf 42334217674757) (lf 42334217674757)) (node (lf 64324987297813) (lf 109962840309806) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 137999849668616) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1098975075497836556) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 13691543628) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 7084306415907579953182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 11812167702) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 11811880982) (lf 1024123) (lf 1024123))) (node (node (lf 100616656707719) (lf 1080973869248479299) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 107762542051396) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 9003056034351061729318) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 9003074085033454960744) (lf 2483134469)) (node (lf 96218744414351) (lf 7896161305839299887120) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 9298113881832055013440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 135251742343176) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 10402775048) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 9076842996352382992396) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777399822) (lf 16912449603) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 9371765731446508404766) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 9002758795676143108132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1333122667058069512) (lf 100065222246416) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8412634141899923931268) (lf 8265096202707324796972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1062958374113345606) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 129754184122448) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849681) (lf 123155906297886) (lf 132503030849681) (lf 132503030849681)) (node (lf 122059348295822) (lf 9371954905720602493000) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007368016167084) (lf 134148203872264) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 10939924496) (lf 96217938911367) (lf 96217938911367)) (node (lf 1581239) (lf 131954281152576) (lf 1581239) (lf 1581239)) (node (lf 5973401685) (lf 1130531059214909452) (lf 5973401685) (lf 5973401685)) (node (lf 1135041811574325428) (lf 78071231807502) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 417827) (lf 1144006675268616232) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1044926383417786406) (lf 17114587295) (lf 17114587295)) (node (lf 1153061709118619838) (lf 1153030367264423972) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3154468875) (lf 9297870661063897497616) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 8265006131814288850990) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 129752774836312) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 17181311086) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300038) (lf 3162467) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 8855446079352376918102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946257) (lf 96766418649100) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879456911) (lf 11274838056) (lf 11879456911) (lf 11879456911)) (node (lf 417835) (lf 117661971955796) (lf 417835) (lf 417835)) (node (lf 680011) (lf 1130533258372415502) (lf 680011) (lf 680011)) (node (lf 140204310192311) (lf 135251742343188) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692565637) (lf 864791194952532022) (lf 125905692565637) (lf 125905692565637)) (node (lf 17248559295) (lf 7527136365566029725736) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 16845766744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 1153051257985663012) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11068532857727317475340) (lf 7084333429808762830864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333810761) (lf 9298059832039456702516) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388457) (lf 140754334679156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506477) (lf 1044943972181082182) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 140753326932048) (lf 1597575)) (node (lf 8707709976289488437388) (lf 9371810759746200797200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 7527172407557188288576) (lf 1663115) (lf 1663115)) (node (lf 68727060930637) (lf 96768163627016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170917) (lf 123156980039726) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632900) (lf 16845766664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1153029266142167052) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 14228414548) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389140541) (lf 7379472335485979164702) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 135250333057046) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 17181310998) (lf 2072827) (lf 2072827))) (node (node (lf 8486322024707362447522) (lf 963886879429279828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 8264952087519248678956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 140748629327910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 140753326948460) (lf 4630814725)) (node (lf 855780697969082510) (lf 9298239956233342550032) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 130306960629957) (lf 9371954901322555981888) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 107758045659144) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512784544503480342) (lf 112162400469046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426780905495) (lf 138005219033096) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 96766552883214) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552459918) (lf 783713201077731358) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 9371810767442782191646) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 140754334023716) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 96768029818916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879653543) (lf 116557896908816) (lf 11879653543) (lf 11879653543)) (node (lf 12027664485213765386246) (lf 8855446056262632734764) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1130538759688732742) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 17181311056) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766673) (lf 94569274638376) (lf 106114751766673) (lf 106114751766673)) (node (lf 122059348295822) (lf 9298113888429124780108) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007367613317292) (lf 129749620555784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6420178585566483398790) (lf 756694357259911184) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482921) (lf 116561655005256) (lf 1482921) (lf 1482921)) (node (lf 53332287332425) (lf 1107970729880502284) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800679) (lf 1044913185855569934) (lf 8523800679) (lf 8523800679))) (node (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 7084324435803647606824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517712) (lf 137999850258470) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002353) (lf 90167336108068) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11611234443) (lf 7527028265980833103888) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 7822320302841473335342) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108013067185733798) (lf 17180876888) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3162407) (lf 891820483728162884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 3691405331) (lf 105564659515436) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 129752774959212) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138960) (lf 738667310071709708) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 139652204838996) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 11812429844) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 129749620490260) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412526037914533249156) (lf 918839888039215168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559281) (lf 9298023796645367906344) (lf 17248559281) (lf 17248559281)) (node (lf 1876131) (lf 138004548419692) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 96768164036646) (lf 3162371) (lf 3162371))) (node (node (lf 97318390292621) (lf 9371729694952907980816) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877828) (lf 9298167918430513791028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 76971719622664) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457327) (lf 1044943972181147718) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 127550328864848) (lf 548871)) (node (lf 97318390243469) (lf 7084369458605781860368) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839325892) (lf 8265006136212335362102) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 96766552817672) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 137998238859272) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314353) (lf 9076545758776975998988) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46732801122309) (lf 12214362166) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564827) (lf 131956428636256) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 138004547862548) (lf 1827019) (lf 1827019)) (node (lf 7986815065) (lf 140753326931988) (lf 7986815065) (lf 7986815065))) (node (node (lf 30239724199943) (lf 1080969474624847936) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 8855337967672552390696) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 135251742646390) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 140749300875302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1099005860212703320) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 9298059812248247402512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930162339885) (lf 107763951239176) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 774698310208405636) (lf 3252619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443154597) (lf 105565196386356) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269653364932) (lf 16844980232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 140746884251660) (lf 16309182643) (lf 16309182643))) (node (node (lf 221195) (lf 15033172003) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 7895990176750040891422) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 138000521789476) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347516) (lf 135247849717782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1107993270875504708) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 108863462965318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 107763146522757) (lf 3490125) (lf 107763146522757) (lf 107763146522757)) (node (lf 97318524526737) (lf 98966650126366) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062962225558880396) (lf 9298077857433082495048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091565) (lf 108857557303304) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577388711) (lf 138550679928886) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568553951430) (lf 747682759690207244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 96766553358350) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843345) (lf 1134996726899245086) (lf 1843345) (lf 1843345)) (node (lf 8523341855) (lf 8265060166213724373022) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 882796796832153638) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 1107982276363206692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637749925) (lf 139647641436176) (lf 15637749925) (lf 15637749925)) (node (lf 13490512007) (lf 7379517380278345973806) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 138004279394384) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 135251742343256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 22541129293829) (lf 22541129293829)) (node (lf 132503030800529) (lf 109962437656616) (lf 132503030800529) (lf 132503030800529)) (node (lf 53331750395921) (lf 9298167931624653324364) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 1108013059601661960) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361882121) (lf 954842291477438480) (lf 44531361882121) (lf 44531361882121)) (node (lf 499755) (lf 139651399532616) (lf 499755) (lf 499755)) (node (lf 761939) (lf 882790748645785614) (lf 761939) (lf 761939)) (node (lf 69826975162455) (lf 11811340308) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274378863047984037892) (lf 1008901984982138926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 7379481348182792060968) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 107763951951940) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358772929) (lf 90167336173604) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8633859947400709554314) (lf 6641602564839673528336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 1099005862830047336) (lf 7584161865) (lf 7584161865)) (node (lf 3326247) (lf 140750642348100) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 135247849783376) (lf 1138821)) (node (lf 130304812884133) (lf 8264961079325340647440) (lf 130304812884133) (lf 130304812884133)) (node (lf 15570903238) (lf 8265042165009354391606) (lf 15570903238) (lf 15570903238)) (node (lf 1941613) (lf 11811340296) (lf 1941613) (lf 1941613))) (node (node (lf 24740152582149) (lf 3162479) (lf 24740152582149) (lf 24740152582149)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 90170355646472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663525040) (lf 96766419140620) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 30238650327059) (lf 13422362659) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 139654083887216) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 137999849668630) (lf 2056403) (lf 2056403)) (node (lf 206716105719896) (lf 91264834125846) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 88859811120685952352403462) (lf 954873083104755784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 17181925552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 140748629082150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 17180770392) (lf 2483101701)) (node (lf 97318524510375) (lf 8855355968876922372112) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 8855355995265201438784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 127555160834056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 3449251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258023) (lf 117659824472116) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 138004279394312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679221) (lf 1107962482066653196) (lf 7852679221) (lf 7852679221))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 7822230222052832739358) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1044925283906158628) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 792724804888477732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1333088032240467976) (lf 94567664025616) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 125908377182341) (lf 9371846803936382615596) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 138001997561926) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 140750777352262) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 132503030849705) (lf 112160789856286) (lf 132503030849705) (lf 132503030849705)) (node (lf 13624729743) (lf 9298122893429356281928) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 5906235400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405033) (lf 116561118134336) (lf 12282405033) (lf 12282405033)) (node (lf 135254830145734) (lf 85221547048972) (lf 135254830145734) (lf 135254830145734)) (node (lf 1135041812513980596) (lf 1107982274886811662) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 963862690173468712) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 9298113863140357341214) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 137999850012710) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953151) (lf 1153029267752779812) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3154485291) (lf 7379409277394614468624) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 7527136368864564609070) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 17181925456) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 140753059053672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8855301943827497320592) (lf 123156577386536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843385361) (lf 9298167936022699835476) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 140753863868424) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225023080250834952) (lf 10940039198) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516139) (lf 131955086458956) (lf 516139) (lf 516139)) (node (lf 778315) (lf 1044920335231418382) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 11811815444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 7084369471799921393704) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 11812429904) (lf 843877) (lf 843877)) (node (lf 141303419248833) (lf 9003056033251550101540) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 59927477723149) (lf 9297933711458680799248) (lf 59927477723149) (lf 59927477723149)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 129752774852716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 1153049061109858372) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1108013059601662032) (lf 1138823)) (node (lf 8707655931444491223180) (lf 7822284257551779889168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 8265105215404137693238) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 90165859352584) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363464594523139899412) (lf 112161863598126) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48933972254741) (lf 11811381256) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 1107982274752593932) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 7379454321087469649950) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 10402594838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 127555160834070) (lf 1040507) (lf 1040507))) (node (node (lf 100617059360903) (lf 1144024264971190339) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734143692805) (lf 9371954888128416448552) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 107762542116932) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 9076843010646034153510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 140753058513000) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 9298113855443775946768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 8265105220901695832128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 17181310984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (node (lf 11437512784544503578662) (lf 139650057355316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 16845225992) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 1153051256375050252) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572064459407374) (lf 17046986878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 7379562407478526738462) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 137999716040740) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653501) (lf 1153012775078117412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 97318121824421) (lf 105562780467216) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 8265105209906579554348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1130533262130511942) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 11812061264) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (node (lf 106114751766697) (lf 131951999451166) (lf 106114751766697) (lf 106114751766697)) (node (lf 13557612686) (lf 9298239987019668127816) (lf 13557612686) (lf 13557612686)) (node (lf 8855504637150434525356) (lf 135247849717768) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 9664225296) (lf 10671480967) (lf 10671480967)) (node (lf 1499305) (lf 138551351017536) (lf 1499305) (lf 1499305)) (node (lf 53332287348809) (lf 1062934733606715404) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 1044913185855504398) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9298167906335885885470) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130531060959739942) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 90165859713060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7181033515) (lf 9371657637358869921808) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 9298023799943902789678) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 134150821412952) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1108019660563857524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083120300036) (lf 3195235) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 95669054717996) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 9371954913417183887446) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 1107962482066096140) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456909) (lf 11543085091) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558540946620442) (lf 123159530176596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007691) (lf 1098963530759962638) (lf 1007691) (lf 1007691)) (node (lf 135805189939383) (lf 17181310996) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6641602578041397330052) (lf 1008906383028650038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581245) (lf 7822284270745919422504) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 127555161251944) (lf 1892581) (lf 1892581)) (node (lf 9482770506746634698944) (lf 140748495110180) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11068532865973856059404) (lf 7822203192758487072784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 8265060178308352278580) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 140754334695542) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522861) (lf 1062958370958999622) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 17180770384) (lf 1204363)) (node (lf 1433647) (lf 7527172381168909221904) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 7822320312737077985344) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 91264834125832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443154611) (lf 131953073193006) (lf 16443154611) (lf 16443154611)) (node (lf 102762974726248130400632852) (lf 107762541953032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 891789697939456012) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044239291965446) (lf 14227767363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 17181925398) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 108857020432406) (lf 2089211) (lf 2089211))) (node (node (lf 8486285992611741450374) (lf 1144030864524427348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 8855247897879028072492) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 107763951337540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 78582687194285503361908741) (lf 3457353) (lf 1153056760912593012) (lf 78582687194285503361908741)) (node (lf 855780697969049742) (lf 9372080975723843518480) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 9298239982621621616704) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 1044942872669356040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603750407) (lf 3473789) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388647) (lf 116560447045686) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038939215151174) (lf 17181925384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 78070694461454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302673) (lf 819744752982736926) (lf 1302673) (lf 1302673)) (node (lf 4228309023) (lf 7896107270340352737310) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 96768163627035) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513899808129212) (lf 1044931881579905060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104984289447) (lf 117657408552976) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736542807803314182) (lf 9298167914032467279916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 140754334302278) (lf 7449944167) (lf 7449944167)) (node (lf 3162391) (lf 127555160834136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 95668786282536) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 9371900864724097204300) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 134148203937800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 774708755769425936) (lf 1187857) (lf 1187857)) (node (lf 1581225) (lf 117661166649416) (lf 1581225) (lf 1581225)) (node (lf 6510288981) (lf 85221680775182) (lf 6510288981) (lf 6510288981)) (node (lf 8523800663) (lf 1098956382189322254) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 7527046293573482151976) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1098969578946330662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002337) (lf 1098968476817162276) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15772000427) (lf 7822176171160722800656) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 8265042160611307880494) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 17181925464) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 891820484265033796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 7717969971) (lf 109962706092076) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 16845226011) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921232) (lf 738667310608580620) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422740499) (lf 12080021539) (lf 3422740499) (lf 3422740499)) (node (lf 1548443) (lf 123159664394326) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 11812167700) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 7382630420) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2105537) (lf 7527172394363048755240) (lf 2105537) (lf 2105537)) (node (lf 1925351) (lf 11812429934) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 1044931881714122790) (lf 3187075) (lf 3187075))) (node (node (lf 130304007577771) (lf 7084360451406527102992) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754491495030974873608) (lf 9371954894725486215220) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8855486620552901755048) (lf 1044912086343319560) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391797) (lf 1062958370959065158) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p38722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf021dec385096e0ef28e2c3fb1ead470e8d78072a38322cc3ce8072a37f00b477541fd841607f418a51bd87063d5c77584b7092e0f041cd90ab106946ee43287e481570834055842108823d2c0188398a37344c443f51b78caa46d62c386cca3670e0c2d08495073546c60df8f3aa35f1e9c40b883b077d133e1c283bc899b133428284cea35b120c26551ab8d3a16d42c751a9892e0e6a82ec38b20b9469e15a9196a34b00bc0158e7ca3470e141e08119231a20da8d0c5cb097a0f028cfc88500e6467643287a4a33716a430051998d9a0a1432e519782a246423f0c7e10f57229c3d55195940601ca8c9c4ad0932304a8c8c5c300ae06328c7c69d0dfd1f8e3f1918d912a1f0a8c5c54b0786131a854c061215146262a784caa30f15443a9518586b242e25cdcba117e20c8c5cd4ba1863a0c6418d8ba0a307140427d83550ead46060ab804102ed1b5619c853b22391b4620a84548cbb1b542bd86d08cb319742bc8658a2ff1c542928093222a18a40fb917d917e1fce44f87f2a2f71ad435c8c348fef20943fb51798b7205fa8bbc07d014d45d634e86cea2e71a742da86cea2e30b141608314a2df1634013516d8b62110432e516ba016401c3399008a2d3205c4434167829e00d40f68166a2cf01f406e516580fa02aa8b1c71f0e3a1dd2380c69d0da51bf637e85810e0145867da8fb70ce63eca21bc34b086d457e7dc8fb30e123ec240ac8d105ee209440a4807915e201a8aec215043a0774054515b80fa02a28acc12d0151455e24286a8a27f44fc7d9515582b6077401351538b9601441df914300e945160289144a2a3006c2c7514f8b9e0efe1c283bea29b0e1402d83c094071f743ce4a01a29a280c3598a00a29b1ad435c8a36a29701c43e9c7d3229322d43cf51478fba21fa8a2c385077e01c48a1c83311661e728a0c3f907be328a42ac49d117a22bc42a513f9f721c0c7dd513d8b1e1c843518516a2770bdc40c88c7101944e6830836491730cdc1b1478f91721e3c4348560a26f22f4456c70d0f231e444565135863a1c9a899c383073144c64598832a25f140c28a8444a25b053c0b347278e2a1c9a895c71506421c9a893c721224d44a61c1859707d60e623d4c7a90fa9449e34f8516a24b076c04080dca2471b2439e51218a9e04f288fc55506b61d62056c0ad001e02c288ed1110ac1446e296839f0889446638f854d0dea1d5a876c33721d9445e36286bf0b1d445619186290e55444e2b1911186ce13a64378871104110de0ed8245047910ce21984e9086d443e28d84dd0ab9415e292861d20ad44361a78758a217130442c87ca8e7f14c439f51098e3a1cf439f869d0b5e163a883c79f0f07002c3c18780a20b158c3a49103a096219a880c3590eb543fe2d583b0a1fb16640b34ebf809a3afc02880e71e3d3c3e1aa87549d7f039c026804f009601247898f0f1d7e05642ed81bd033d43ee25184a50a2d43e62ab814aa1ef05642ea81bf033d43d6040823501b943ce2d485fca1e30a2418a50ef8a5a1122876c31d06cd436e3c190da8eb71c7c3ad50eb8716055c0228026a1d3120c28b50e78b6210f41d850e58b6210f41dc50e38a5a145a870c8b50f71437e43f888f9166223a86ec5b9008a0ed286dc7b902114366432882e8fb722d43e9478d8f1a1f6a86bc10b0f7b1e343de4085825a021286ac0df029508c6118822f062942d685a839aa14722d43dc810a8f8f428c3e34ebf9d7e08cc78750d38a52434620a8444a19f05c401350c5a18a1f1a3cdc7c70f364336433856283471c7c0d185d90eb5432e0a18a4aa193076c121823ca18f036c11e50c5918e219a861c5870d9d43060ed823ca17f14b425450bda14a158a85dc14114b542e638f85510eb142de0ac85db03451ea645387a8a0fb41f444750b5821a42ce41690b1912a1eea445c8a7111542be34e86cca15b1c7439f50ab916a20a2854c5db0341429e44588a71055215e46388568fdf22ec3f750a5a0aa21a2851c8c7116d216e438885a90b31e4442c50a194b6050456c509f905e21943ec509d8a62112a84dc32720fd411e2ba9047104d1d5638f8754a13320a445a8880a12f0cec1a28bcca12b1ad41908728a12717a40b08f3e918b231433d5091900222bc45e508f83b608e2846c5d10bf5422e0ed864f02de0852844c5a90d9e16042fd46058aee1bea301c6030aee1812462c8c5118e226244ec3ab09611e563ca889ca10f412c45b5085859a420e1858240a103056c0ae8314a0ff076c10c507d9166209a83dc2fd048141e638e832f0ca21d0282fc33520bd41de3ca87b101d541d683183628f67208407587978f2e1eca839c81b0fff22ec3ff5071871e0e4428b506f89aa11fc24f489b913619fa836c61f03ed41ae1409066a0d30c74572506783b60cac18a50658e2a1ad41b1872720c7415440d5061866e0cd45e3505f84ee0ae282ec5b5076d416e3e887dd91661f7243ac36b06d1208e1b187998f32208a3bfc77f10ea15d23fec89f0ff91fe646387f8a0b3120c25550578cf61cac44dc89b20ab22ec45c505382460ce41b3813520a32064827c8c70f8d413646787cf90e21f3a825c8c7118941261958214a08f22cc43a504586ce0dae46288c710310da61b582e306d1159e091853b067204ca2b2c56709ca1592821c60d061e145a820c41b08a5) (ReplayFast.packedGroup 6 0x1f7c82388b50bfa20a43418399085a3d6a2b9c38304e21a0c7ad842d0732429c2b947e782a206948ff91dd1eb620bc2168865111a1f942b9821f031e17247ae457384e209ac33881e91eba082e303862e834301e473e8f3b0006172c798837b02a2019c03281a501be3d442e781a10556082c10f818f0fce205c41d91ba84170dec2b941a1870a0b841478f571dd63c2c25b80fd0782436c41a40798006019c03281a501be068479d8079041642d2823c3830b52169c7af8f5b0d2e46cc3039046a16b3d5c7988f610b9a480c7a5838302a20dec3dd82ab0ae6087c0c787df116a20a48ed47bb87060b841478f571dd63c2c07e8497216915ce8f382708417000c0d2807924063d2c1c185d303423cc479d806700ca037c6968d2b23fe3d6c7ab91dd105e20b4432889510f61f9444b87bb0ae63b041bd87810bfa09cc2d48f5f092a43dc170828f1dd6082c78550f785820b140fe478182a219c47ae85c9044a181c8e4818f0cda0aac3c0457381be15ca3c0c7430df515ce7ab92031e9605446968d2b06f615cc10f8f5d0b92063c15582e1051e3bac78580fd092e04322b9c37b0ba6459c138826b02721a1c0fe911f058202ae35286fa80f3000c0d0806700ca037c7a88f310b9e0e1479d8151034a3d5c7758f0b01fa12dc8de83c11e9620d441c88370b56010c45a8865112a21dc4148781112e1f0c005811d00f20aac15a80ab1ec23d6c2e891c90bfa47d437d422f81fa0472105c0fd0219068600181a501be05642ea819f03420d4479d822f1a5a34ac1bd82bf062a082c8f3827284633d742ea8159034a067c10f8f51240a15cc2e391e11eb506fe44b866e8007000c027804b04623cc2058c1c923ce180a001c0031ec202c47988f0b237e17340a882b5232a0632058d1bf0b9639f40588f5101be06fa2e5c0e104633cec1068ec0837f3cec03981bf24063d2c1c190f70ba61e7c45a8f57105246cc1cc8f5f084216a42fe82490159083611990f68163037c2e58231005200c48d28f4b1e76110410680b08b07160c8eac585004d46ee028914e8b9701440018f611eb6172c7988f0b070a0ad48d091d1237620e2118c0031ec2014411891d48b97000c7b085cb00a20eec2ea8f3b21ee06fc10f85731eba478641c860710ca225c337867123b317f430185ab081147562e583bea3970e342d38043080a470622083b48007000c79891c11ea2472c1c685d11a5a34ac0148031234a3d2c2d5840507a60ed426184c5087f10fc21d8516a3973d5c02791caa3a716ac8f651cd8986145a8e5d1e100e547060018f31009e472c02791b1a37e01ca164c54b0a2d08c68e08832800717446968d2b02b2000c7a88f572362067c0d0920305923d2c785838300620134039879f116a20a48ea91b307363d7c2488f3b0b521a74366832d0461000e0ac85d100a246c40d082ab1e16473403980031eae12dc08e87c3112a20dc2b951cd80a21e9c40b883b0ae73d741dec5c7077d01de7ac83bd239a06942c88f3b00ee174c90185fd1e961a0c2ce8f5a80ef01dc8e691d31e623cec0d28f511ec2013c2b9856f1eba3d5c8e3883910ca1f948ec91e7241147667b082b51e1501de8e691d31e62013c0d285910ae215bc2e891ff0c023d6c2cd859d1ebe3d2c2028f571ea201dc8c784b323b20f028e9d1cd0baa474c7ab51f780a2471a8e6d20100ea4732165c2c905960c52335c7a523ee19aa905c56f228948067ad859d1e9647348f8d1df240547367a880511eae00042b8856f0f4e205c41d83c1096e3c2a1decf59239a0ef22ffc4050bfd47960269200a39b47342d381a523e2174c8f251f1a39a47fc7b091f11ea148260c7821f044a3b041bd80f504e1481e45a88770ae948162d381a523c947fe2d381a50ba247928fcc159034147368e685d3034a3d5c9018f4b00624814798804f23f217f42d491ff1ebd48168e68f570ba6474a901c5d3080a16ac30051d382b206940cf8f3b04663b0402591d30b5616a47a58f5f240300c48ffd1b323fb452403751d3a3a63d8a8fdc60323f3479c79d51f790ca225a8e6cf51239a17447b091f180a23d5c8e391d9906622cc3ce91f6a39b3d6c7ab81a51e7601448f891d91e62173c03b815100a247348fbd1bf00dd47d63a186711eba47ce303866aa39b0e143cf87a7116a205c43b883b239247341e04077855601dc78551f19ec2471c41988b30f3a01bc0188f4b0b5647ba03bc051070a12dc03b83c0a3df17f48f3c6871ec5472634a91c90ae94766028838502b217540d08f0b05560b1c7b091a1097a01de4198837116622543ce87c300de000c08e4075a3b2174c2d391e6800301d40008076a3db10142fd51eb858e06828f4c38300620e6a8f3d1df0bf947968ec85fca36b46d432951e38d3a1cbc36651d98d023d8a1decf59077a3d5c8ec8f31009e01d48f0c79f116a20a48f0840523ba3d2a8f0c5d323ba3d2c2d5860123bf072479d51dd870600c48edc39b092e3baa8eccf570ba605640e08f0b0342013415582c700ea3d843ce84b911661efc08e80fd1dd545268a48828a3af00c48d951d580620e6c8d984911ebe16a438051d38baa06fc34385fca3a305442e7818ca39f22ec434855ea39b12cc37f51cb8f4e205c41d914ea393181c7ae43bd9ea201447ab80750f4e205c41d83bd1e15471e1c285cb096a)) (q (ReplayFast.packedGroup 6 0x229627d88a4916742c400548af8bb60f4a453c5d307a5229627f845491471c5482b489f864645fa0d1c15903452276391904290fb0c8c836487b871646aa43cc14f21f921c638a911490df1c7489148658292432a431c52d113904c60918130826b048c09a472d8e2a1cb20b5c14f02d505a60a78168873b0e0c1ce4137824604da099c1230265063e0a8818e87830e141e0418b82a2062a3a2c7170e891d2e38b874a8e8f1c5c3a348618486422a412c71521291ca638a87288e571c5439547498e2e1d22405c82510151ed641287b4901f21c4407484790e221ba40bc871108d1e2e40b878a8f4f205c3d3478990ca1e223e2c8650f8900fe44f803e908b227c422483f913e20fa3f4c89f0fd11ec644f87b0900322bc400485f9176217a3f5c8bb0fd51e1e45d8786908722ec421469b918e1a6a408c8c71021200e463880283b3229c0ec484d914e21323bec8b30ef91a6e451869a90bf229434d457590fa15d242ec87b0ae9204e43c857489f3218c27c481190ba13e2407c86109f11fae42f84f885ef204c17b479390220bda3c3c80f05ed07663f581d8807f1e4c01f400b8f0e002a3c2c78500151df63be800a8f131e24005478b8f16002a873c72f0b5e46da872c5870ca9437602d91d0a1b70f948fb50b782ae45e285ac72122ad059e2cf8166a0f31c7c8c3506b80b6453a7b1c12922411cfe38e873e9ec31c7c8864f5f8716439a7aec38b21c93d6e1c590fe9eb3017487a41038256040a354c7210d51079e0ad81e68ea71c7c3a947578e3e1d5a3acc71f0eb1067e0ac819e833b05640ce417f82ae05fa0bec15702f905e60ab817882f7055c0bd419b82b2066a1d9c38b07650ee61c583b88c1b1c8c306473d8e3a1cf239dc71d0e751ce638e873887a70e341e9428d82ba0a32247c391091d05de0ab8176827b04a409e47418e3a1d021dac38b07690ec61c583b09eaf1544880420d80ba08327a8c35522313d2e38f911e9e77018485b4f3187164372785c53120f1087624184c6842f085c17e821c9dd713fc22c47e380ae054411787e3232120ce1f78832834316c40d04e1586a241aa449c2bf06291f0e20a84488f4b46e42f740039c2a224c3d281a51c2a000c0d58f310f8601844468f610e0e3d5a696c159058e17640ce47c39e161f0c77548b58aa6225620a84528f87000c70a87a503563cc43e1805d08ad1f0e70a80fd00063d441f383850f4a06ac7988159034a3cec4468f61234212f441b88950f8604741558f58911b056444647a59c2a000c8e287a490a7127443487b99176214a3d2ce150f4a3cc40278e150f723d5a443c05f105303d406e47b980061c1c3848f611ebe3d8c78587b91dd51e963d28f571e7606f469647b9800600b469580fd0f3e1e9c45a881710521ee44438f5d0b7e20cc7a590a91eb6164c33985eea15316d48f1872f092245cc147810c90670e0c2cb91a88f4b1e942598e1500063d441c285c100a20f0441988b30f3a46c2853c12f02951e967ab8e151e16000c3838f610e123d7c8538f31009e46c400190a71e62170c3d387a5102e219441d87e5232e0aac8c785d71ea2225e1c28896a14f1764163918ea08f154c0a5439b87060e6a0c6c15103193d660cd823308ad3b0607080709cfb16bc8f140b1809a34ac058822e9a5b000c0ac90a9058e1c1c7b04d2b805a01ca069c0d3004d225e25b83c0912701347854891a39e214a446c5d923d52226304851690ef1e9c8b485ee9073452403944c5898a4732001c0031eb220e41ea91fa9073477c7ac482f88a2145a406c6070fcf19bc2ba8891116a21da3efc52d09551e8e29c91048f0322d4444445b882a145a22bc4570a0e116a2b7c8a7112506fe463880d05ed02c63e188950f45000e7ac8003037e017c7608e151e16018479885d300923d5c79d81c924063d2c05883cb0ade3d8415a84b923de0e0c2c880771dd515be1c1856f0d063d6c2ce91dd105e20a445a88650fbe224443d87808adf07246968d2b0bfa15ec2b786ff01be038416082c51cfa07f43dfc37b04e51eee2e991d28b9703f424b803b021915ce07b821a837f3d640df80028ae30cac15444cf8a8a15b21dec69d0df106fe0df8f3100923c2c70a8f510b9e0e147ab84b7078220cc459879d077a20dc44a87c3106a22d43dc8eeb005a03f408e82ab1e760dec170828f02110ef60d291b0837f012402e8ec11e1607042ea8f511eae476425b8671099e3cec3418f5d1eb63bac2e383bd0c0e03f441c91a310ca02ec0df44cf9e1638547ab84b71dd600b403787a7102e20ec267456f8b5616a47a591e51ebd000e0018e148963056485444ad895a13f425843b787160eda1ccc5d10bf901e62868507098d01de01d849701fa0e6c08e882700eb22cc3df40039eb201dc03c800300ea3d6c2ce91f11e9508c628684c683430e2c02191c080f301e40d08f311ea201447ab82311ec2471c25a88371dd63c2c44a80fd056a1f0c08e4231834a014400185910ae215bc2e891ff0bfa3d6c2cd8f5f0d3a3c2c25b83c1107220dc4328895112e1f0c78585d123ea3bac37d80fd055604720d0cf5100f2014411840799ea246fc02880030ade470a032c41508b1000e06f8003034a019403380791cfa172c79d8f3102a20dec0d085d324063d2c7ab83830f760aac3f38f610b9a15cc10f818f1eba) (q (ReplayFast.packedGroup 6 0x140c2888393085a112c67e8d730952125c57453258fb246748f75323a26645240384c9f993e011464753218a760b9a22ec38d08b9257e17f830f043214542818d7b19924c842248d2503da257c2158d6ea64333246bd85150256140c096815721d6009c2258d67085a246298fc33906c9257e095812d12ba257c013531d880a072a98dc687199e0fe4669486f8a5e0cb44375319854e05e298bc6350c82163a98ac391071a1322989c5b10b5e129a988c51f24ed4c3e1b2930d900e2072985c3a308214c260f0823ca60f18fc319858ea60b1b04363858ea60714e491191030ac14c062c085770da5488e1a09222a5ff159407587b58f6a21ca97ec50d0a0e132a173c13503f343142b041f583f20b9c0fa52fb849e4bb297cd04f068e04d4059845c8463152c118845ca5ef120c97ac54b0786132259ec5390a762cf2979c34d06b61de2978c3ed07d639a2977cfe71c860fe47f752ed832208ea975c0c9079e115a974c5770afe4b9e32d868ca5cb280c0c652e38bbe072a11fc31b254105fe2db817e847708fc182823aa5c3152c26552df819a095411e52dd80be0f4a96dc76325ad4b6632e8fd8a5af0d643ac52ab8d6a0c8c30f8727117a22fc40087f325554b561b192d386d61d1a968c5d903394b3e28f8824a59b073c44f52cb8916040a849c37d21254b2619490aca58f13f4265419b80ba066a962c4b108ad4b0e33292c1868e15043a452bf8bd23f3a95ec32315c9231623288c4a57716cc0bd52b98a4a1caa40ac7170dc209dc40a8746a56f1a8c24752b5816608f23f6c1bf0fda07ca959c5511ec14ac62d98178a55f060c1135091a1220a62956c43509de1572955c16103e64aa617a8298a54f19943a252a58a36137c2ae52a382f216dc2d98740a44714e4911449f89be127a950c1cf03ed4a7e31485250e5921c62928870a53b033422c529b89aa1acc3865299883a031404252978f12217294ac6ed0de64a4e32186370b1d497e29e925ea5230cec3a3528f86421af4394528d8a8e1d7c945c3550eb14a0e04f9282a513076c12380cd250f0d6411e52858cca1d22941c099004d4a062838448a4ff16c41db527d901e230293dd0750e5149e62a09224a4ef0d8c93ad0630e5549ce2868448a43b4874217527183020ada09bc33f0a7e045c3718137057249be40387caa4db3cec22b526b86b208e402e823ca4d31b843a3922b0e15499e8258748a4cb121c0815263834e3dfa930c7991161497e36f8746a4bb17a433f525b8c1e1caa92cc4830991495e35c870ca4ab0f342c7525383060ada928c6e1249f17a4385524d80ba009a925c665118948562bd9214914711a445152498c8e42b2923c8c1108e1572922c6492487028c10c48c5918a1d22920d17d03e548fe26c8564a47b0d1c3a3904d026948ee4649239a0aa209291bc2a90616085291ac5230d661ca2919c4ef086948c63148b0ca45f421c394522d8e1a48ae3c888caa45307ac3c352278dd21d1a912c34124471b843a3522184ee06fa90fc5d50339216e42d88cea43b205c460521b8b6e05e290cc8bf108a10d290bc21303be194a90ac5870ca5484e0c88236a42316b40bc5143809e0f942e7807322860f022ffc5ab0bfd1e4e2cc802f0f3e1e743ed87dd10f205a48d8831f039e1e4a8f7d1ef00e51e4e2e1804f2362063413b833d04561ff43c94833805a34ac8a48832a243126c890520f837e1fb40fb51eb805a0fc48de41bb8b7247aa0bec1bb02f9483618a86a1051948260cf8e1523f1481602183b2a40316e402283b8a3ff00ac8a251fb83ce0c528fbc02f00e547d62c385790da53b06015804b1d8147c607a838104e147be75f8000a3db070c153817ca3d701141db4877805616fc073867710ee01c2086c10d02d1479e11291b08f4b16fc3d251e58b4a44cc896842103d245928ddc1bb2375474e2d591d2905f113c41751e3909a1e828f0c5a5226543d62d290f4a3bf171c01580e72289477620b860c8faf10a407a89dc821b1f5c08651db8ba610148cd51d98b92013c072822500e2280c0c551d3880a0ed28e8c5db033d473e0fd8314a39b171c028802b01ce0efc8a1806ea13344cc84c85eea39316dc0be51c789f6132a8e2c32b20fd470e2d6817aa383120c16451bf8a5a1f0a3c6c8310f1a05a28dec497073546ee2ea85ad23f2067c0be8e1502f546e62dc817c916716e40bd403b80760e0c07e88b30b9546de2a580648faf42c43eb51b18b8606ac0c54805900a0ae2226c04f035634aa223c44709fe11328d5c6490d19432e8658036912f1234352810280b3016444b51a990ce158203fc60b00fd46962b087eb10d1468e2ec819ea343078c2c751978a0a143422c44558a16145422a51918afe194a8c3c553027901fe03f81e6a2ff109c8945105a20a11da8bcc415088545a61aa8314a2af0df4139514f8a4e12a2891c1110f051e961df86770f49415e2948442806f00dc82b51218b420e6a88fc55306a604f23c2c2f9059903063c280c0a23316ac1da51158ba21802886c28302050ef62e883bc8f570a1c08147858f561e12882c84d105543fe2d887c2a1fb155409e50f788320212842c351210943d62149132a1974264836509590320d92845d04f026541b62cb85eea0af10a489450438b620ed2463c5050a1a11523f0c0c10fc2062a45dc5050955) (ReplayFast.packedGroup 6 0x1a148ab482990ee20a465649518dea0b3243bc8771aaa069c6974877835606b46904829992606a464747d78b6608440bd479384124aea086c5a3052a0432090c1211b91160e82d912c87830c3c17f812d015202b40208214841b04ac096815900c2009a090c5150242478a0dbc5a5007a452c8964121836e34cc0908cd7025a04a46bd80f303de07a4206805f041a03746cf821f046600f42d28def1ab2172465881a7009e264c896420d8242335c021838b1af603cc0f781b71a6604ac096812900be03740138583046609241218def1ab217fc6f081a90cee25420f7c5150a0604b405680a7038b010c22141b78242335c0e281b7040e35ea0e2c1c31af506de02085150a0604b405788b3088504860438cb519e6048451681c51ab201744af81b7106107166588181038a06946c88d7b024216b465a8cf3010e1454285837b03de114c2e985fc838b048465880e7196a33cc28a8503010e1124095812d041a37841e0895f21d607143eb8d9e878300ac02780710f3a44c43ee812900be36d468d85cf21ba0f040e381171481083665880e70056013c038879f2156048465a8cf30a2a140c0438449025604b42ef80371b3e43ac798805f081d0486658802b01ce32d463e81211a6608346f083f9035a16644148d59009e21dc3c98070905332d46798087025a04a402e895f046620a2418c2332671083665a8cf3010e20c46ac820d00ba0162418cd331062367c5168cb1034e333a516ca2d1961333e658804f0b5600ac0738cb519e614542818087089201c43ce9131199e0ed44dc800d01ea257a667c40520d636d2418ccb10056039c65a8cf307da43d46bd8831041a1e9c6ac804f034e01c2663c57d076932d605991ee96bf47b42554a2d87ee37523f0c2250b921f82443c3d500dd07be99b830f05fe07bc02c821900ba2d7c6b741ef910e087c11981ef199e353499a86871b8a370465283fb0056013c0d59195236107be0f78687266907be443823304aa092410f80b30a2a140c99b84490ce21a24206838d00be331c0f78c81195a324c658842b14d210ac095812d0b8606a448a8a81004e023c65a8c9f0c0e45fc83e866e83df14542819337089232046588129085627ac50a89d103de0ce41b28819209e04d429d8541145a1d8c5194cc7a66e331c073933a998f19c466b8cdb198e4c6c66985c9009e46c48a38db0a6774cdc4d68d91085626ea998c541026936466ac81ab1bc12d7e02c805f199214542818449193201640068b5f1b2235ec21581ed1a4a470c459923d08162dfa5afc5150a06112464c8059001a35ec6a0842b26762d7c69291c32479221e998812d0252221c206533b83da069c5af4db18b2606ac2f74d9187aa0fe41f683e11b6244646c853398a2a142c8e88452a66f4ccc34291ef266b142c281812901ea15b40a55333a3de4cc602c805f08194cbe8288364a65335dc1f38d6aa3a301848e8532787f216640d68876a63b1fcc40f4ceb99d64c7407080e319494c7664080e5199d33ae6428cc101ce33aa98ac129029548f66a081ab1aed47be28a91e38a1611628d9c0c901f1450e25b9142998700b466150e1999232640738d6ea18715f401350a9871a114a6cac6810bf9361e1878307025a04a411c80dc9b07013423b91e300dd34ae2a0923c9a07430c32a47a9a242475c68140978f52025a4c9d05b031520de1f983f91b291c063cf806c881b14542858452873700ac8f741b987160e342064059906e01646bb8d7303721c04689812b025a0e6c013838b071a35ac20684b713250e6e1cd8d76906f01646bb81b90256142c0969315004e0e6e0ab81591a4a35040d48836837335cc02c8d771992257c1cd8d4103721c1c6c341b9a63a00a42ec8c9907f606e46b38d2b1a250e6e1cd870187f632621cdc39b0b864c74664830f05fe140c28887071b0e1c042f786710e12360c6c585af0d3a1cbc73e86cf054e12a410983ab0cb11c060148885233a47bc64c439b835632620dcc88d034a06e48f78d250f3e42ac3ed91b3073605a46c18491051e16bc3804d2b809a0fec98e80290a160c1c0228d2519fa06b407e8d2b0f3e43843ed8169052a360c3838d870d3a0b1c85487590df54c762cb85991ace0114692516f82e2084a48cc04d1a2520de0e588f28b1704ac096858b22dd016628a812b0a0604b441b8059004e0e2c6b7844519920e2c6b38429123101666b98cc902ae349401a82ff061e084c2c48159106e160c4af85a72652069499383d50bf2195c6b7912f263a35ac64c805100b2039c3ce8070a6534ca464c405982b235042e7913100b2344a994c1571a4a05646a081a711e5160e095812d0b0520de41b81a512be4ca4996c5a721b7436c2fe53298a2a142c2e98452906f20dc6b38d730a06144467e80470952125c0e38a6a906f257c66480451a4a326467e8837193200a46b99329264e17542e985d11a8235ac6c384b522854ca664c83d5080a35bc6b591cd1afd4c9e2d38d8b0d0217ea86dc6811b1520de2858511034a069c6a0888d0baa47e46c38d13055601346b984cb097208bc8c6883721b635ac20288a692bf0c3c17f821912be35ec66493271ace32646b9932926570fdc6b75329993235cc0228d2503da00a42858511264a06940d38d41111a361c2658d1309722a12992d32502cd4c9e6648d7b0a2a)))) (q (q (ReplayFast.packedGroup 6 0x76c1384da7812607da6d2c54b08b1367e0ed82149b370f0c2664d95868a492a6c8c34124d11e8e38b87a29b0f1514660405b87be016a108c5a304211f8602a87e0906f1a1441b4d7f8b8636c26bdc31d262135de01a9324893f146c24f4d7387d6432a6b5c3452509338620a8ce099bb092466e478d8b461e326b3c48b25c1357e1309244889b0fec2264d5987c247326aac04f23cd1c6601a90f48d371c6434d485f8e32217a0ecc15303b133e62a08cf899ef0d0467b4d518a8a01926a6c54519a1351e29487c292bf00f48f047a98f52257a699c5b7263134be291928e8bff174c2ff4d2586464a7a0bec5ad02f9348618e90649a3b41d48954cef8aa633ba106c38d041922ce02288b2915f01844574d1b808a42da68cd04b1a2f150467c8d138dae132a686c51d08ca158a684d2a903e1341679881a1042533f6461879921d933e61a3874699ef14f49134cf386360d82677c35701b604f2676c4530a2e339e2eb84c307a5338e29c856099c343fc2224cdf99ba163c390828520cd33760c9908e99b714ec26c81170982159c27381f899af032c4cd4cd38ef64612668c5290ad9333e88581329993412c3a4874509e60abc0df4cc3860a0be412c82149983116427f856c997714ec2b18867209e10dc65ac0b3026932c620a85310ca2112264fc5611933440c3a34c9386a2484a647c4e90ac5322e11c823d00fa4932644c31d2469321620a8a230891320623480ea98fb1d8c2b64a23944611625e6c6510e7d28b63cd81349447459c02f8452939f0d643aa499b86b643f2471c33506c123765e6818318010af621c843d0a2d0aee15e82ed057519b6303866c906b013c8d848338a5a10548e047d9825604b43ec47a58b5e46d23c6c29502d1016e02d87a48b8f0e7c20845c18392180a206c1c90731062e0c58c98877f169401e88dc8423448414a878c803b00748a8418b9afe048447188331ade17040c58d6b081a01442d0812d0b8e477c8a283bf1992037c07288350342029c67190ab0fb6359c10891e51a49238e015899b19912376899909f225920ce6b7818b1ad610342d08409106633248ef8d7e906704842e0818b1ad6103402885a1025a266c22080af22b207a410880df1a4a01c43cf87db241644b2206c3e11add062e0c5932b1ae5062e206805f19c60e342e0820d1a26350402781510b4204a40c590e119920004015807b0f3e03e41e783c71446273c4719122831710341c685c1041a017c6a0804f024216844cd80730f3a1f740c58d7e881b0e342e0820d1a82013c20685a1024204ac0968059004e266c8e581571ace34942d2883300e61e7c85587db23c244b42108a2c8b83003402c80431ace1704419c3f11ae5170620681211066003402c80290b4235046b78d7f23b2170467148338baa070499645c181e2361a206c1210b8210341ea81a118f910362068d768fb3055c0208026881b35bc2e08c89081a010c2d08d6719fa1f64671804b106635ca3ecc0f10b4204846bf85bf0cee41b444090ab0fb6321464080ac881b3224206838d0b821684090820d0fb2324c46e8c8f191601c2647c12b025a0124027802702ae348246ec5c119121f64649840d071a08342d0815f0396323c038804b11b9324e090812d01be029c640909f1909237646e8070991f0484645c79f2156321246ec12b025a0124027802719c203c446e47d9881a0e341068c890b82168409680af22b207a406f8c8b10f21f648ce8071009e012c0788ce09917048409680af04223492644c5c113360482642c421088235bc8948d669903168409081e9042221e4692499b825a266a516c1e9015d266e0148031005e359c6928441042202ba2e0c0590b8201746a0899b265235dc51685c321c216848a28d6a945b00ac66445c1933635ac02c804921c216846bb83e70b8247fc2e083e70b4233048d78a2c98fb35dc1f98d66831717240c5822519c528b60388ec11985266e02c805f00c216846a08ce31aee33246b7802b07f247646bf4919a17a1caa41dd0a50e55168609081a50b42257c64c923d12321f5c02c8061107524666bb81ad1a4920ee64c895f034a4ca46b58d77123206b42e08d25077e1f5c41d90e119921e9c015806e92bf06944af93330faf01043eb495f92be20b24c9c5a71b29257e2ea85a7034a436a416cd411a4a069c64c45a1824220b42d048378e5e20c61be8772905b142c41685d30a2a114a416c6830b4e06942fe47a9834a169c34183988f2701143c945a1824206944af815f0b661e4c1049319005201140bc828f0f52168464f8cad195232242cb83ef237a20b485885cb1915168641885a11a3206ac68648319ba206ac6a845a1906234146f38d9b0b4231f2418c1ab106e33e46af8a2d1a8d1ea6090895f0b6606941048179051e4c643c98045095a00a4006804102be142c2888831111a132c4c9899b0f5233bc6768cdf19ee339c41b8a2d945a475a4cdcd191a2e1c1c68e47a98096266c6e88d9719a2375c41b80e123fa1ea24cdc99b097237ac6d38d090b2e31f68f58a2da166172a4cdc921145a34244cd8cdc945b28b43838d04945b266c3838cd29337012c03d803b1b361c246d249938a1614442658029193e32a46448c811916321465d83830b96125c07e807b00a612e43db899b0ef9257e0d285150a1620a4418845890ef) (q (ReplayFast.packedGroup 6 0x1fa45838ac3153a29bc0c185e9036606c40af934f02964d445768469250b4a1407553518ca208540e69285044d4d3e04380e104260734113534d83ae1984115534ba406111a99fc75d23094cce2a88064a65b33cc543532b8c8a1cfa8dec0df237a052c7a58b0aa37b0424584875d16152cce93487a98dae42c2084c0df248a0c743d4833b06ca206482582dd16661c943a18775051e037c13881089a2f152c2418d16845f02cc03241099dee3c7471b80fd009a00b408487b700ea46f492f822ea37b01d467b927902312cce3d487250e861dd4599831d06760d9440c904b05a22b0c93c933ea19f0d5c0a54b33863a0cec1b288192096206c82a82d12656200c16e91bd14de2ccc56190cf153a060c370832b19120adc57b827524d70aa48f0cf3109592cce18e833b06ca29bc40c904b209e2a748f0914701662ccc03251e195860c7419d8365130a20628dec2dd063a0cec1b288192096206c82a82d1265629bc8f091bc966714d42a99225166546f619d831d22ce2b0c54e872b0c1e32243708af724d212b4059868918ab101422b49858dc249a23d4c0df0f520b74392828f130a1dec62a827116164ccc0a54c558c063f3c71b8fc907f631442f48b84972f010c25447a981be1c94147898505a20b745cb90cf161629bc1b48ae11036207c2f6806b20aa1fa40d98ac3237a060c2968a9d082a15447ab8453239a32b43d491ca972f0b745cb81db04922c2c935835926963d5a5cbc0df0e4a0a3c4c282d105ba0c748ab8361103e1fa49a68beb18aa306c5cb806b03064cb29a6c0df02960b4416e899b22ae02cc56190b10dae0c741b0881914de49a454e534b911a423a9a4c0b3268f0f0c22b5345896213329a1c39508654d068268132a677154c99d533f99de295299ec28324c94cee06d8064a67305748f55337867641d299ad2b52661496e82a925aa50313ec94053338aaa1dec96b532d8bda06ca995c6ab0e5213949128ac2a6531c8c0ef8314855b048c82787f9055a06fa8a3c541228d4c960328aec9993332411447978f2e03b298dc31d265d08b63fe822ca5c3206482792e0a0ef41dc3e651a181ae468298cc36126234144099526990061fe40c19268a5c329549478afea5772a7405d8a54a57301ac2f681b4a553139409a8a5499db019420a80d719d9088617a8221056d4a7e1a18134a52b415439540d381b2034a06ac12b0506419a067c0d5019d4a3e05d834320b549b60cd926ca50b02cc4cd5269a4a60bd4113524da526487c2c7524b84361a14109524599de052a870c52d21c1489e1cf8446a43f17cc3465213916612b2905d051026947fe19b83391651468606880268347068c02e899a88bb0c2c17e830f2341033e0678026871f0e3c22e51fd850a1aa28f7c61f176147b620d860ca3d70a0c0134985930a2b4a8f2c52d073e378425342ad844e0ab40985195916e413c09a4985930a183c8ca831d06d2206c82a87270d5647866e491bca13f1bcc84f50dd839a07da3cbc7971041261618e8b0b156243744c2855123c2433c20a91cb08a6479413582cf22ae0d8440d905523d614b48de51eb8aa2105422983c507861c7c3e1851714460d6c3ad91e78d461bfa8f2c68d080a0da4221881b0a5a41548de51e38a1a114a8f0c551219e01948efc0db0295442e11c910b0479105e20b841903cd475e16e826aa39f175c37f51cd8e3e440428b85d70d46130c37f51cb8a0614540f78448a37b322457b51a1a102468418a51b186720cd459951af8082470a8abc33722ad448602e888ca21701748fc50cf86d2206c576905510e22a1a4c2c32b2242260c8678637130a082434286830aa241e43ac8303081e10441548cdf878a21ea4c2c6430c6e183c4c189850316442c3408cdf22a20b746038bd516f6060c8d7840f0786474461b86e31f0945462a88355252a1d6a66fc55106b245448808cdf236146be6038bd513062dec69681831efe3df420784110e120f1443d8f82a21715448c287590d222f541aa85f90be2301c0ce90f516f5433e88591211306261434685f30be2052c2a8832b0e3e04a41ad90b70eb60c2c0ee81df0b1e1a74351918701ae0aa408190cea24346bc89051b5877210428d8d08f01b222328d7c649232b183c18e83691036415439591678a4a2bb28abc335179145461ac90c0a2970a1418a5121a242442e885814aa28f02ec09a45bb874a1b2c2dd51458af615dc37f510b8aa20cac38f812906b63d2c885875b0d0e0b4420783c3078a1bfc8c79129850a0aa26dacdb505511f5644587d4a2431a342f985f10aa242a4890814aa2470c5484081df0b1d44862a8832b0e3e04a41ad9081216e1d6c18581dd03be163c8c3869d0656035c44b90cf055142a61c790a8a16f0cac85b510b86560a748e750ff80860ee287ec6a30b1d43d60c18f86a1bb1dec86e50e1873e110a040c08103cd43767a5814aa1b717a40c18fcf243e3e1a865c171042d42de10a90b3853a0c52858c55506b61d6a84fc6ed0b1d41f62968deea0db163c1cf8485094d369e3148da6a0d7077c8ee5065866a41d282dc53f02693b0619c8134913f0c74438889f1186208e17788229bdf0e7c8bc4deb8a1a12a26f3c1170a7e04ca44dc61d08d2226c6eb4de18a1a110a6ebc61d2571375645984109b930e7c2564db58616086a6d8c2170436) (ReplayFast.packedGroup 6 0x4a12689c4831a254cd61a39334a4f30c849f49341116e2bfc6eb8d2f15da20cc57b4de7867e379a937c8b7104948ee91d9278a37301148dc42b9822e14fc15c926f0265506e7c1819b1d9950661b090730531505e05c8ab0a82b16a4367541384320854a08c0412391503e71683e91c4d5036010801301510e461c8838b094d31de3ae8f4a982f31dc60b8c1a98ef1b843718c76a7a34f4440c540b863607ca916c6e124595026969836881730b6c05c4ed59daa3a840708e4ea80f1d848c254058a820d1c0995403865a1b242978740a6630d1c99854018a5a112c28684aea7ff0f0c11853fd864620649e78ad298cb18a463253fb8792103a0f5c1eb0e4d4cb62a5932ca7f302cc11d52c5a58a08ea9fbc5870afe1bfa9fac48327e70e7c85f48b18b5e1952405c80b11614fc62ec86fea7df41143a453ed82b6056411c53e781a64f9a8bec41b238121f6191861f10fa45f439353eb832608ea450c7f711414fa638b833f0246413c8259331056202cc0df81cd04794f9e11d9309032e009a158c3410a8233e41588132a7cb2c2c6958a54a2971c848a5539995861b8458550e98a5a43a2703d3991c0e03840728e8ea5c7057c97153e38d5a1dfa676d0b10aaa1c7c67653e18bf21a429efc69d0c0a1b329eec85b097d4f6e2458516a7b30dac679525588b2115c20d925489a31b5c268443190861ee421884f509394f5e049862903e9105e20b8314a7ab02ec69553d38a6219143a053d1a09633e2970c3670e8a4b82664c3450ff233229e7c33b06cd4a5e0c48187252d088619e904b100608840df53cd839e07c29e5c7c308864f26021917692bf109c4af53c7868a199411553c58a5a110a9e1c5e70cfd34961918d2522fa369a9e0c55300c94efe2eb86faa77b0cf41a28c1a89831b8c23f84d5022e1302883d10700e54eee1a1834516b14ece1a793b2a773020418a40838a26020c20d91faa76f16bc2d48688a76b143c28084a8a7671d9485c53ab8dc611fc667c53f199d498e0ed824304293cfe9d58f3f24c638ba9d5d3ab035606b47974d918a8236429d8c55320e10a8618582a104294ebe38e832b216e085428182a70e814eb671b8f87034e3d229b9c32b053a4dca9d5ce13035238729d4c3b92402010c10953a786561b1c326873a845b060c11653a58dbe34aa9d1c3c508ad4e86324868ea73f4a4c8f6858ea73b1dec7a54cb58a7e32d260bc6df182d442e7ab85d9221544968928314a737060c70e537384060c52738d3731c6d1d3637f874d24b1381e7038e7101ce3b1a9ccce071bf2038c71553978ba21d6a9cac6e11a554e4e1e193918a96114a9c7c30b04254e3636682a8a54f4a9c712538b8a96478a9c4c5a70b5236d29c3c5d10df54e162f3867ca707123c28b53418a7e0d1c67b811726814e061a1904ca6ff0d1492f537da3420a0c18a537b8aa6468409e40b981722b4a116c0bb228e199411687cca6f33a4471680e11d9102e61af80b8a09b19948a3904d25814dde13a82a8a6e309240ed90c786ae431a3a2c54b06aa1d129a7c35521714cb646384c8a64b4b4479d84cca54f386c0d48e68a4a315541ad81a2a19f492c599c30b0551261618e87288e8b1bd43ad427f89e61d1a11fc1db065a191c1248741054e0852084c81906d102e608485e516660cec16e82d1265a206482590cf14de2b0c3708cf912562bb45438a55017233bc54e40b981262064825881b06761b843a384f319f21d1492f87ef10064dc40c189850cce19a40aa827d04fe0aec05c81190f82481c313823ea19f042459982d105ba108419d932d10321fe4825904f14de433c54e8a871586451c0c181cf24be29541138aff0a9e02cc99251598dae33e2867cac30dc233e499d8a548bcb0c6c54341af8dae366a084d34f065a2ccc3a182dd05a204243bc8bcd06d22c1c40c881f103a412c3ca8791035e2b0c92886e10d5633e439d860f0bca497453745e588d233bc5a341af86762b0c37092a7153904269a7832d0e3a2ccc08480df0c8e4ddc0d781db0492471410a804122b20a748679066835f19c416882dd03d20cb419d83691032206c40f881d209e412c40188430fd21e445618a6f153a33dc3708183130a451c9298745057602e413a815501fe09fc333866902321f040d782a90d561c2c2f2892b240d06be3c08ac30dc21d1c27284ef02be06c40d785e501c20394903862d086a245a9bbd34f0c8e0b4416e832d16663c2c153937703b6092410a537786d22064825904f067629bc54e8ac324be451c3708aff14aa49a42a7822ea6eb2a743328b06a6e73a640708ed0a4a3494453753719006412c38b81bf0dc208861108744930b206419d898514dd4dbe2eb858ea6db152c45746358c6a47729b5c649042d4da61e2840898c311a4630536788fe045c667536583c647b29b1c50d0991337e2088cdf081d478e8f184c8a6c319d4075535f8c4249729aec5e70e214d6e679931d047d4d661e18408a6af33cc40c9355a09e02ec156c2ad09e204d2599c2d116654d4e29f9052a6a31cc48389304a69f042458450dba0e24422599cb3301be4912599d15721b60b74996881915862c2c54e8a6f22ae037c0a5899b01662cca8dec6c91b91436e8de8b0b01be0b74138934f160e2b0c54e90db14dd4d3e06f82dd04e20cac8ab877b06d2206440f87f90f62))) (q (ReplayFast.packedGroup 6 0x50be0598319066e086410b81cd02be05b4113935b23421adc35780fb252d4b8e6768a9d1e161aac298865115a602e4558855502520c6419b8929125a1c7c20a8517224e0b5c561899b26b6057c10b80a52342121c221905f8b6a1b4a676cad3153a02e45588319066e0d9c40d9055161233b48b3882499db02e45588ad3153a0c6419b8367103641545848d2f15ee14b43bd864902521a342fc8cec8d3733fc06f814b1e96046a33ec367103a1e449ad92e30e15198e2d9865283ff33fc06f81ff0295124e010801b01b907fea1d800b04b633fc08d80b9124e24ac5588a9d15a62c1c19b831906c2206c40f881d0ffe1ec43c882d7158609dc2498aed08d2266c0598c8101da021c048808b1d7e07fc57b86b90536041488385e709c21c420ffcab106b62b0c18c833706c2266c12d8b07103e1e54094871f0a5e198c3a0860f03fe19fc18a85df0bce50bc570882f081d198e7a58319066e0d8440e87911032200c4958927125a0d6c38f812921021aac397935b02be086c0ef911721621b5c378905f0e1a2bfc08984db220d124e5588ac304ee2b4c18c8a9d066e0d8440e879110361ffc40c87f91256249c2aa835b025e04a438f8f0b0d560a6c4cd80b3269a198c57b87a9020a50fc13b8803066e417c15b870d0e16015c08c81890926178c3e2869b10b9198e2988f0b0ca250e22f0c6630bc219f2a1fc6e309aa1c32a1cd43903fa1054298851709464272a1ed06b213d50ee67f80df0296002c12d8cff273a046aa1cd42f08b531be35c8c6ea4430cf491054378aa250d684f875aa8671bd48d6542b814a084aa14c6a709160a3208dc11b14dd509e47193d18dc24f4208dc2df02364352a12c2770531506627d8eeaa7fb090c0c88351211d4fbe19d93eea7d3123435453e59c6e3a640738fbca7971234081411b99de046a9dec72105160c529ccc01f002202a295dc39507f932168279334823729bc585800b190a046c05c8ab1153a29549dd9381228e2c1c827825b0c8e206495d8ad325c30c649e752bb8ed61a3a642c11b16162a74a0b93bb01be2c2452a92bb27ca0c8435a91470dbe1f2457f9055104a1c9c28c91670c1e152c642411b823629ba08fc27725c1046e5858a9d02822b4c16b88b101722ac438b831906ce20648258ac304ee1b8411084f32521001608f800502354dd61e1840ea6c31c742978483105e13229adc27728314d5e1908dd6a6ab1ac490352fb8b860632970c7170dc2088295ac60f0cf5205637088148017037c67f800b029549c6371905e8f671ecc1b4400b99de002a40ac34104ee048c2a08cf91a56205446580b3039a201c9388236a553183c3558740a4531aac35c873d0a5e2bda8c6c69d0df544ae30792c88017002c06f814b19ff0b7c5374cb58d5e1adc2ba42658ba6163a005c00b150d0226355942480170504132800b153a2b4c63b8337039e02e4558831f16161c5c0448ac304ee50b440c904b037e13cc5859399252108ae29886450f85061e2988645082a4f2a044c2d714dd002e0a0812f0172037c1378cb514de249c4958ab1153a2c1c569831f039e0cdc6798819103620744cd87f910061e44059822721621b5c115808f01120b5c5618277030e417c66480fd0efa002c3db918d0216046467dc4d524ad332667d8cff0f0d08ae19b8cf310321fe40e7822b103e1ec49b0935a996b02e45588141063e2a745858ad326ea073c65a871706ce20643fc8cc904562b0c059911e996b0cdc1a28c3c91634ef45e4834117d51fb68288de685ef06448424265961244ac53780b90e2a29545588a8702460c8417b826515a60ce43f6824f11620d6465a8ac304ee33cc40c881b209e06fc82a81cd256a4aa44124cb5849e0ce405c8ab1064206449978cb491632a1c5698b0b27fa227c8278aed082a4cc405992fb1b4a2b0c9a08afe8fdb29545698339150e02e45588321153a073c3f68b0b11624d5c561520f903233ca458ca55067202e4558832125c11fb68a3904f27f9099654387ed284e2a1c3f6834b04ca0b4c5618a5516160d1c2a080b915620c840919399102a4f940e692b48fdb4ecc52a8a9d0686073c05c8ab10642048c38a8b0b228e1f243c3827705a62b0a17bc0b915622a1c8958a5514de2c1c30f82f7241e2b0c19f87ed14de44ac17b88b106b202e45588a55241e2b0c13b833f150e2c1c30f832102461c5412586b50e4e22dc40181bf039a48a47ab48b181be052c5838b0b14aa0bdc9078ac3150e187c05c8ab10642092c1a5818b27d249e445b850f0a021c8c6be8d2f0caa22c42d884a715ed483e5438b07241e2c2c1698cd2996b3d5c37a823b196a2bfa907c61f01722ac41a382d30fdb348456942f7950e2c1c30f80b915620c8452a81231256249c38a8a9d2576073c1a1929515a60b4c561827726aa0bdc3c387ed241e22dc3e787fb02ca058c04492a902624d34113872d021e50aa94ad0ed20a6206c2729294a25744ac5845229a85208e2895c14114de02e438a8ab1150e2b4c19086b506d2206c3ff9055104a44ac27682d7158609dc19a9229053150c636b9188a85f121c242828ca85b0cd4679542b8d624a5aa14c6d724e1340e2d78d02a84f1d948c2542582be0a62955d2ab160d508e0e687868f8f1f1c41254218a9646b2987d30f20bd507e2d584aca83b06a414c5285810e) (q (ReplayFast.packedGroup 6 0x3bc479e81a70421487e320921ea3c71a3422385f924052cde3b28b3721f13a361e98581091d39f602f85d700b252741e94b378aae1d74299855121521c7c094835b2162478c1959081166e1bc4375949d25264104346858f174716b42d49236966f0d6c38f812923c60cac8408ba30aa20b4406d90b10aae1d7429990a927ee4514746835b0e3e04a40d190b1228a0cac16e91150d1a39f49b982a906162cdc79f9446966f4e6c59b549f866a35ea59bcb371e7e276a9cdc213010e02cc59b8f3f28ee2dfa8f1cba30aa20b4485881290aae1d74299871f2736478ca4ec4c3105d4e6e1ad90b127ee451432d868d272e493616e8600974742c41ad812905a21544854871f0aae2e8c195908127360f0c37886eb208249329cdc35b0e3e04a4195908121621d74299855121524fdc8a28e8d065642c41ad855127361bfc9cb946aa7370a1434e840924020aa2746c44f22792e8e2a88ba307864d8c9c94ba38aa20b4406d90b10252155c3ae85330e3e4fdc8a2865b0d1a17c437f86a3105e42c49fb808102520d6c3ae91450cb61a342f886ff229617e40d180ad054610241dc80291ab228d4746949b08ce039c7188e13152e29a49cd81ed1745526e7898f7b1c563e9ca4d80029d1b3a147468df91cf639e4a4dc1a7228535667d48fc31f623a446ac8e2ca93316b488a549789b226024a3c94124f6251aa4ac51f0a3a2d22a49c51f1309524679882a70959523e28f851d186152363ad914b239d522e2368c46a91342048f5d1eb0629521e76494751de23f0c7168f7d1f6200b48ec5485908e158aa41d06306d1520651a83c328ff137c2718a20946b136426f8a34a8fb13fc229527b863a49eaa3dc5ed0e2151e6a3c9320a8cb0cdca325479a8a60d0c19f8bc4a8ef119c97f54759f6238b41f68fa0a0eb322418e9074a8e7206440d904f20aa51c429d8134a8e313645a9546f9f823a440f68f3ca8db14ec19c8a2c966f3efc71683e71f512c762718b36962b0da440c881b209e4154a2a8b15163a21c45a14b53969632245a9546ba8c6113c2075469a65e04d2a33c34326412c7658e84e11641519619a8b2497b711b42338bda983f138c26f8c1ea8c74e4c8e78452a8c3119c5bf4c979936325c0df545f867a494aa2ec3ed0421516e439879906d151662718b7298bb147c28e851b18b92d0e2718b42967f14ec29b8b3f09c22d2aa2bc339026a4e368278108980b13646024b3989b22ce258ac4df16890b9e5b78b79162a14fc19f82e6877f109c1df417b82f64e32a2ac53b1d81514e29d833905cd514699e91a0a89f211c2b2544d8bbe1a32a25c283234151263148d7a8f2f1e5c1b4544789b2138c5c14c2b98722e9c4388c2a96fb14dc25f4b5d96fa0c8c5ae5335a09e076c12383512669345e8258d16a88b105405190eea78711849e150458676411492f54438a5e154485682f90eb1505e8228d6a96b30cec19c8b58a61f22cc9589181088d44ae281912b0b414ace29791170e791fee0a2800b138109fe3328541024609dc1a0871718f2073c46487c904fd1d2e0c880cd046d09fe3fd874b04fe08a2955c339287549e618a82bf046d280e18e9052906b0d3c3aa444d906a280c226526f8b6e1b3a637c3b509592fe65fc8c6f17f92fe635a8bf89eb33d6416540238926008c2c75229866a4c3a005c0df2452052c7a5800aa4534acc00550fd803e006406e5071a0e243f428b5225882a110c223850303f9008e00e802301b93a4e7428df903563a4a6c8c6a505190ae619f82b89b17048c52a48b1a44a49ba34dd0631171002e58580b91562002c06f814b19de2c1c00580df0d3609c454e86651fa908b60d58f8680174aac1938141045a2c1c00582d514aa2b0c2f492291b2108b658392ab045a0d2c1228d8b1b1e050416a8b0914aa49e4561422d960e0b54458814104594afe0d48e50845b002c54e8ac3045a29528a3c345228d4aaea0b869b255602e406f835f04e62c1c0058a8702c23d2490892bea5574aaca0b4bf98d662fe2955cad30d362a1c00580b902c24aac194944106f63d22955c00b25562c22a20d21b25621cea34dc1a50d35431e1128f868cfb0c64863867c85370c6414d543b8c3e348213fc2b502650886825871704fe0882a1cc31906cd50be18e872aa44b0c8408fd04b023e13cc912542b8912145a8f7ce2d1c5e0f8c714513d8bae44f267fc47f072a127260dc33f068e306a63cc1cf063e1e1a396c3210e590a4e3f78787052607ca632c4ed0e552ef65de8c67177e188463c4bbd977a18748f74bbd98ca2ef2005c00b14dd2f361978bcc801733fc06f800b0295431e0c0811b84ee0cd4471930d056d002e005811b03b6090c86352e382da50aa676d05111c507fe1978314823729bc67f80df0296002c0ff832f16121c5467f8ad3153a0cdc05c8ab1062e07a4876881910361ffc82a811b0ce2348435a882509da149467682d7158533b619b827726b606fc14d859f03ae00e431787d52259046e005811b19fe07fc197939c925b05bc10b41ff99fe037c0a5869b0236002c67f81ff19da1d7458392e315da11a456980b915622a7418c833706ce207c3d889291256249c49682d724a22b0c4cd80b3190203b4043809101163afc18c833706ce20643fc80b3269a207c3ca942f0c1e19fc2ef85e70396441c0b680fb2341) (ReplayFast.packedGroup 6 0x413c42b90551856300e25f8de708fe300a5bbc1e7078e431436b83c30aa2104490082d1291a0c5c09f8b6598ba45a470b81fd14962d945bc8b7716de14ec1a1936683fb1b540fe4b33a1860ee2108c74f0346067c07c845707860f1c9d183d50aa2116420e851521520b44962926d0dfe0a1434e8b3305520cac0578029008608448b4c4d909be2bd2335cb371e75067e16e819e80db3a84804900b1f16401c72786070b9206ac027802b0cd601b28a8cff3200e0f9c72750ff949a117c52750c58aa249b48d190af86aa1d6a0cfc1a301ea067a7c0c71f166e101a79cc32b246d2cce2c68041015e009c19582012779101e41785d7293a479a0cfc1a3033e1a3479c8d730c1e062c06280c9019a032c2a890a90eba1d94078840708a641042868f810cb60cac73e926d16653e062be85b31f012cce0d185510eca1d7406580cd019203140cf8f3901e2101c229850d20821a34307818b21521c7c32d832b215e16042c285dd0d9a1d3c85e8b33042542f6195820302e247aa857c32b0c1e062c3ae8f53060a1d3c109815725260a9c8fe4f5386561c7c3ad9081215e4a4c142914b04060aa273ec71f06aa42048a844078aae1a346b9860f031602cc299855121521c7c7828b37105e39f43ad82f9060a0ccc2034d738b620ec2203c6711ae60f4c24584070afa16cc7a94407880e055c2c482130cb535ce2de83cd1ae6307c59f8f6706d135ce7df8fb11efa3e847168e91035635ca203cc5d07a61224949840728f23efc7be8e2d28ea42ce0d58b169e73067c2ab8f389ecb16c487f4f398eba14cc207868d0c1e062c3ae85510e3e113c1e1882f1e721d6c17c8305082216c41dc93a90022196c2c3848e833f068c3ae87650d02067c7b24f679032206c8279055026a51c27b2cf5b018a032406580b30aae14cc2a890a90e3e03c402c8f6508a614347b3857d0b5a3e06023910d004d3d9e300939705f20c141998219099235647b38c1e9ecb174c453882f0c02122c2be85ad1ea7011c013419f83461d743b285f10be6067c06580b301e21544229850d208242a420483b90026163c7b28f531ab13d96375918a9ea71ef41b4881b28e6415419c9470833f0f0c901844f0346033406485f1033e17cc1ea8681019602cc2ab875d0a66154485480df0eca1c7c3a1867101e201644178f53042e3ce43ad83331e9a3d9c3de4f398aa21a8c79c4f53a406155c29981571eca3d4a7b3d4731de20d927a9c7431e9a3d4c3de4f658656086418281df227a1d6a7a9d1c31de2004424786a30eb60ccca3983669e9b3f0c7e08f7d1f4238b430385c90062013c335806e9e6714ec85e4f0596a612c2778c31b063a2a2a710c11703f130ce86281328347068c2ab87651336052a5a9c745115d07e629d81f90265068e3b285570346052a58ac9ab111f024c52742a3854642ca140c71f050245a2203cb15183d07f61b4881b104241544238b530a6e15820d1c1a30d0e1a143ae87651f020b74203855108a6105406d835b21521c7c13581fb03fa0ecc1d885b51b6907f638f855106b6036c20390b10e8619c4168926d2152036c13581fb02520cac8408453082a143482086d7016613248a281fd221a46820fec26b065642041478029008e021c0fe82852332163c2de8c331c2e3884778859902d21f443ed888f110217bc4ee900b23e640224eec46d08be2772778c0031ece3d347998f530b2e016a710d0071eca396c7828fe928ba409a619cc1f146a0da440c881f0f623bc46194e17a44a385c0d481ad1c41385e70b81ab1e6548967b28e5b034e3e420fdc129065642040fd817126f9101e06d82dd0aa2114c20a850d216209ac20382d1244a1a742da86cca44b48046da83b9099245126dac32b008636d27c0d0b103461d742a8871f1f020b7485885d701b60d6c09486850aa242a43b2871f04d60cac8409225249a111c0dd821b0616077c43d82a8a49b04a41959081014a512c0fe522582521c7c1ad832b2102113c85886850aa242a49c9922507420e8ca1e91a128c65234141869d03f60aa2912c129065642042239225014a512a7c0c5d7089e035c09485570a6620bca4e86a307a63ce6168946283471d940d190f8966f15443a2835507a61bcc3ad45cb86160bf415441a38aa22cdc20a84532162175c2e583c3034646ac324924d17470cac5d141a385ba0d6c2a88b37082a114c85885cb01b61d140d186eb0bae42a479c868d262e055c79f88f29e731d9406d835b0aa22cdc20a84532162172c3a281a30786175c36b80b30d02180490185ad0b52111c043917700521a5460f83691032207c3d88c3329023bc607583f701d130ce8308a9514ce49a455d4695a8ea08422e5c551166e105422990b10bae0d6c094805f21521c7c1e9921f0b960cac324908123c650f437f948d050a1a7410082a88b972cdc2a8841508a6017c85885d707a61b5c06d835b02521d743b2871f05a2068c37f86950d461a742e58681057a175c02f841107a5172e1ea80b3051e1a348f185f92406021c8bb80290082084451a87bd0b960da23dec4d909be30ca2e5c81f103a1ec43c880e90f7a172c7a081a71f011ef65398a6d253629aa2e5c5cb2836069c7a245cb8b36172c7768f79092e136457a45cb82a2069c7a18ee91e723c2430385c90b960e0c3de857484233df47e28e2d1f42))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc3cc836914950b9e05080268423147c539419f834603d43ae81a30aa22d0c229841502f6067c28684ff0a2a410425280cd00ba032c854868d2626196c209868d0c1e2cfc195875d0e9a02cc3b280f124960c143ad86d724b20b9c5898211163a0cfc602421184225192589c74d167214ec09a821116e61f2ca2c8c0505ca201c15c925317a50b9e70b947905ce2c4ca4f8b1a9687068c07a81a301e2068c252868d0eca1d740bd819f01922cdc38f855121520314307818b16f22dd4321863706562d0c925830b060a056c154875b0d864dba5a1c17b0346067c25280c90d1a1c7c2a890a9018a183c0c58b7929212ce659c8d7b16852de6296883321a220bc1e983ab090e47525bac0cd00ba032c059874d0c1e101ca48874d16ea3bc479f945896e714ec09a87c9209e415440c88670e560d945b94b759e7e51641b488191036413c82a872b28aa2d0a5b9c563184a117c61844a5833e068c066805d018a032c2a8817b0eba1d94343868116e6114c28684ff082a156c59f8601272e174417c83050666131c10a84a50ab32e5c05744a5967e02cc6ac84a909560ed435580290e9a526c2ac84a5167249ec5a14b738ba6480c30086cb0959067e0cf840f0be205ec0d18551033e114c2ad86810d0e1d7427f850d2082032c05990a90eca03c425586ab0d86163c0ab82171ab2132420a855105a21bfc3ad83330e9a251c29d84a596ba04d2152c157054a1b0c949419f878a068c06280c90aa242a40bd871f033e10441cf83a5074e2dcc3078685031612943ae80f116ea196c2c48b77a67a009a5bac32b219e0a96342860f03161c7c0ab90bd25260c0c3a790b4853b0a94875829d24c92dce07a868c894b1294251882e833f05ec0d186810d0e1d743b2819e842314ec8c59052833f17cc066805d019602cc2a890a901be19c40788211033d2d763e4904f20aa20645ae84d918552d768c5931e833f480c25686c30d561d341e283c307aa15443a182d1033e1d6c182833323da163c7a689470a7604d4827881906d2525a0d1c7650aae068c0a54b3f9e6212a23a6c51f0a3a2bc234ac6c32169017602e90c48cd722cc254455b89fe143436585ab094d0a7e007800d01b9068e4cd85510eca1d740bd81a3053e114c20a850d208219ac06b80db218a42a41ad81290e3e4cf43a68f310d2a0cac84082d126f6010c925830b05521aac264855b14ce2774a2391508ab7385c271855b16ba2cfc26c8c20967f41a459f4b5d8a3e14746234b3fa0c22d748898537189d156e2ad8b3f16ba284c5b7c46718392d76830927a967f289c2338c468d2b09ac34a85b10d191d3622984ff1bd51a5613592e6853f19ac06b80db218a154485490b106b604a438f85d71f020f4c28c852d0dd6524414f84a50d2a331ca28469580260ebc021858f0d2a18dc6da469584d61a3479f860f054a51641b4881b20aa3bc43958a72854b3efc7488e2d1e7a3df47d88fc3009e4c9a14fd33d025212b4365829f054a07f484080ad008e4dea335c55106b64e5c30086cb283d068e0d1817a88270cac73e41fd8656448a0d1c551215242c416881a3082251ac1d3858d28a1068e2a885f1033e114c3a6850d09fe1b0c255419f8786480c8c784ac82f70b740d18551033e019407880f501921054229817b253a1d74065876504221a043248551082a114c59b866b03ce019405990a9080e307c4c78ef103fa0f3498b84890dd6132a0fec3d3167e175c3ad833303f9101ea3c8fbf1efa3ec471683f9216508469a5868c83fb3d9c1b2417b834615440cf841508a61d7403280f501e2478c34082dd0aa2019407a841508a603c48f180c900b2487c168817a83cf147c28d8afa82f719242a8841508a6019438f84111baa4c2c7ae84070eb60c0c17c82a9224e05ea0cfc2dd0aa2068c0cf84590836107434a825504c2079c34386850422115c78285150a1a104c3ae87650ce20b4466b83bb0aa2037c07b81fc89773bc493d86d514b107f63a181fd16ca12ea4c7c4e309be263a25dce1700da12ec46ecb7308be2dd225dcc5d1de21b5487f41fd8e3e1d0c90082a306661d3c26581fd09c6136426f8c4a83fb317425d806d16ba07f48618b6f0e063e447f48e5b07da237234ac19f0422068c22b8f050aa2116420e841b0a2a1434854875d01f22ddc3468d730fae1a545bc8ba71e7e132ca234ba79c2e521a5bcc6430eba1d3c2eb8f528d2b1a343eb8d731e0a196c05785af0d292dde3408f5b0ba618042d685a9174602bc34ac0290d2a2d9627184df15b908460d1819f0422099c2fc919901f108460d1819f08ae0f0c1e383bb0aa21d743b2821122021d6c85890c506660d545bb868704c22d9225dc2eb05d23bc4525853b03f21584433904f10ae204425d8ba7064630e225dc4bb18052dbe0fe8a4b0a7615844338869209e41543948c091bce30e25b2c41124022dbc3de918b06ce2064827881b20aa51c42b38c5d16ca12e426f870524f631aa5b7ce1716bb2dbc7788b5c96df31740fe90c316f21b8c5b74b778346067c07c8b7723331a347b2841096ef068c0cf85510422115c1e39101218a0f0c1ea80df0d02480c8b48b76a3170c7426c8b0296ef1d0c3388f4c8423068c0cf84570aa2116420e841b0a2a1d743b2874f04221a1c12a826116ed430e62e81fd149614ec2b0886710d2) (q (ReplayFast.packedGroup 6 0x3f82011c02300da155c1bf80290eea03463239402805304e41bf80d701a2036c2a98129004601b42ab90a905ba0b4499e877522c609ac0cd832d28061b240c390810d0212b405691a1074e22cc602829c80470dfc141832b004601b42ab87750c8e00a420a853127a6237422486c71443010c1db41fb8a72158a014c5570296155c141806d0eea191c01481290aa604e4854916303f60cac84082a10492096c343872503d2008c059867105a2066c4ee8c1f06d2207c41087b1108e28845a180eb0ac6021c29c924b064a0c2c5b982a923421b1c1d8804694432c7451a948126c5277670b8a6713ba401c001900b1c9e40242c9802f10f2181c3ea862c8053155c0a58a210aae0a0c06d806d0eea191c01182dd05a2066c014868c980b3cfc24b402985ba155c03687750c8e0cac5d186010ba612ec3a082a722ba00a4a4d8fb09443155c141806d0eea191c011868d17460cac05982dd05a2445430085d3097613343a082a7042e021c5108b431469300e0ad82149803147428d8c2897c730049818c26974f147428d8be2972f0c749e74b798376111a514ca3308be28a25bac60f03152dce245910c96e30cdc679428385ba0a0a5aec4e315b52d2e2718a948507155c0368283030e2d2a58ed481272228d224bc4e314cd0a0e5ae876b0aae0a0c5ae876b065a1c740118557092e1a3430786331ae6062c056814b0aa6036c06880d7027242a404082a3008e522224bc76b016601b43408f5b163a307c15080ad06d22084423947f16862dc47da8f9f092e3a3a5b8cb430f2e3ed47cf8e8f0ac601ac216853918912c767ad80ad16392d762ab806d16970b6c3ba4b4388da119c26f8c40967f11b42338ada93b72774a3089da967335cc3464b1d9f623e84a3a8e2d1d2210a40738a1e94432c74510845f141628cc58d8a2a944328245108a1f145214849814b1da8ee11b46058c4118922c6e28d930296270da44d2c539191d267629888dd279211224c0c5ab076d254e28f851b1869253e19d911c92970cd493d4947a14a1ca2011c2dd00450a8628e851b15d107f60228db480470dfc01141b58dc22b02041c4d909be2d2a011c9470656020c0da84bb00da155c3ba86470e821b1c011840b0772105482384528047155c03687750656191c25d87410d821b1c8b186870be20a844a5802300fa45e40544023865608648e28305061e077c0fe93b10045252e195838b07721054229850b03fa0c1410a8157273d0a8619582a0928f06d4207808322ee06d425d86810be61f0c1dc84089277136426f899c864b136426f8c6c810706d4207808302e20cac2ab806d036a12ec34386810be208540ef8324810706d4207855700da06d425d86810be217cc0419365064b19ac1bf87748107004c00a84bb053e04a42a984532082163c142866b0eea0c941a680828cd7004c00a855b865a4c143a044bb89f651f2141d1df04d506d60da86870d0a0f1402f838d00da155c1414497885a29a2228c539193d0a0e1c0814b0eea458c094813901b60344196908104d607ec14194892672077c98282a885070cb48408411065a010c6da821b03be4c120dac2db036a01b42ab877505061a3431f864523690a0e2ab806d0eea458c1e183d50ce2177c340920305a21bf4258805f089e23748ad8059065a0e342ab814b027203448409339004e040c27e87410d560a9c141948109760efe79e8f7d034e38b2141c4b1077e0a0c70e8e0f1c1a389c71a82b5092e12e46094283850619aa1dfc55b077e023c7484283850611440738fb48cd73dec0738e8488a30a0c0738003034e35da141ce8b1cf239d473d8e97056a125c0d38b70836b0b6c1e18451089e01b42ab8775065a06d4346860f0c8e1cd4397818b0506375415441b58aae01b43ba83c3078a0f5433885df0d02480c22788dd071a155c0a5813901b60b4433586fd0369237629884428cd7004c0b893af03be4c1479c41b585a247441968029015a011c0af82a70e8213f42ad94810f7a0da440f87e911ba19ac23380e7036a29a2335ceef1e263dec7dd866b1f71237673c8e751d0a3a5c74a866b856a12e48c9455b9f623a447e08f151c5a039c2158d8285070a0c2ad45bb8c7e19141dc455b861a0a149c144bb93c62764911922b0e210efe7d88fc11efa3cf47d08e2d034e0efa152cef1263d08160ab81590395068e18182a8833f183c346417b876a004c2c7406d85ba05ec3ae87650346067c10286850d0e1544032825504c20a9466b845909fe1434335845723a2106c3a690a901be1d0c33880f7095212ac35586cb0d860ed400992550b1e175c3ad833300da136425d927b09c6308225dc4e3189d01b63a68e170976237403642a58aa2116427f850d0836115c8e893a3078604fc33585bb0aa242a425586c30b1e1aac3a682d1231e1d6c199893b128e2d74152927b180a104e6f38980854b13644d242058aa2068c0cf845909fe143422b817b040a0a9434684a9034203e2152c5d30ab61802102c7650eba05ec0d1819f0aa2116420e841b09fe143422b806521524e8c1e38b130d1a4c4c32d82a50e3e154422c851508ae0f1c9d1850d09fe04fc1e18b130d1a106c03293130cb6482485484130656183c3a680f909560814361948d273e0ccc49d94971af63cfc4a9493b9c2e24ec4a78e2112952c4e90184a8894b) (ReplayFast.packedGroup 6 0x183c32289c30b4220cc46c89bf09b219144e185c71372179c80345a19b9a062c2d08761135a271c1258d951361236614e8c0903d23de47b389b706f2146c4de871d0a3220cc4df84d90c7219141948e7d11aa236480887610e5e271c36f900f0ba241b42fd4f7998123d9c4db832906f2146c4de871d053a14648bc873f0e82472c1cf87610ed620cc4dc89c7138626fc27186df0bce403c1de90069ecf0a747bc83790a3626f460485191ece26bc78586510d9245e44d9839f063226e41b184e3289e20827bcc337067226c467789aa9ecf0de428d89bd19e620844238565247e138c4df92f713713d969878f5d82c2000a7a9c31913653d362b28f3989d24f3a61ac0b308ad26762a8845286f30de414e841508a6115c45a85510a9602cc4d589c7274a26fa1bcc51b137a302414e899d0ba60f141e689b9137e11ac4e186450d1a1a2479c83790eba0c5c4db9045138d267628d89bd11aa2364604829d0a323d344dc846b138619143e191790752267478586bf071d267620a899d186a27727a6c8d511b20e7c8bc864b0c72163c88b848509553ce6322940313664cac3ae876b138e3c164db8eef8632411274ac63923b93a2ea2d923e9cfb192c36287409c430d1c92f4e0d8a6e13642b049dd93ba115a0bcc34508a105de0bb8179001a15dc8fc44c18a7e13026dac51f22cd1e3601c878c9a130a2c9f44cdb861e062c30782ff0431331e017800299770d1c65d4c8ba7da322a62ac31f1a11312e2a092f880ef0e0c03b4c2b8dc6336a48cc51f12312dde1d38b7698272bac2698ae886830d045e24bcb82564ef2599c539189615824edc33b066e0cd45e543eb9c7a0fac72d47bd958e4c0c588473586461ca2335c2011e7106e60dc8b330821101e99b8870872321c453e407f82e2011a01dcc2508a5008e011806d0aae36d43ba803b0d0a095403f853101ee1f0a03fc2d10aae1dd48b1807e8507137c528407fa8060cb407a813f08ae50641ae838d18da1b1c360807f0a96369492a8515210101fe1508d8300fe1ef4192808306d22064827904b0ace4a4425c84df2446304a03fcd830ac221cc3cc8369198d00ee2ab806d1b6a1dd4011839100fe0b4401d407f882a191446e85310f86028434685ab01e231541db403b9b6a008c09f806d0aae1dd4203835d065a458c16e803b0a964bac5b9938b21520f341e1807f018a03c422780592102009c141868d240618042d6804685071cd4a15930680ff4e2c1e6854b21524bac1969419232e03e46d284cb0a2a106c37d90811856452c941807e807736d4011813f00da0e44203803b0166360c150866b0ac251e4252403b85ba0e44011855700da36d43ba8407027e0a3c22b94191e760a0c340920318da0a9c01d8ec90cd71ef419280830b774e34998403b9b0619ac3de832501060d1c1b48819209e412c09992910e92014c25c8a9b017a08947768f791e5e053c01d42838046155c0368db50eea0e4420384571e760e3407c82dd0d1a1cbc4ed87d7050616ea203c0cd05ba4b121c8c023027e155c0368db50eea0cb4a0186c901a214bc256860f0d0219143198391095630940c585050906121c8cb929d01660324062808121d60aa416e82d106064ce40cd83a7080e14745758af3157a4d045274407880e307424b4deb9c56069c7bd4a218b5628826eac51d14d136d60a280229b0714e429d853716a9356605d946699af14e429d89d6998f2ae456c8ad12682292a64fc8af08ad326605d929e991f1424289845896cf152c26445bb96ce3cfc2dd4c35802e00340534b8d89c62b7a5c1c5db0b1d2e0619c8cf2963b12ac25486cb146b010c1da49dd9b4a0f4a4edc4411ec926960d681a71f190a0e32293a3191d008e01182828cd738b47be8f3d034e521a0f2c1e50c1916ee2dd8b8109a62e0a2ddc4dd09ae2e320fec1fd07650e3e2c781df273d008e2dd806d0aae28d40a08022847f14e488940238046115c2dd81290aa6155c8b1806d0eea008c22c841b0c8e13fc63689db04b61a1c335823f186a0a9c36086c70e4a01941c7832b03d219c41509187060a492ca06925513ba307ca40832506d22d0c4d249db8c8e0cac3468c030ba64d42335c0230aa601942dd806d0aae4e8c22c84ff0a26106c20e81410656154c09487750c8e30ac33580a916391a562bb83d28b77008c2a985bb13b601b42ab8694984b143427f84aa93b71b2429784590a1a12aa2ddc0230aa6309403285bb08ae1a143408cef186a0b744ed45bb8aa6116420d8065071e1a049d184110b62196c39785ba991f10442ddc32d0b7648040099129260d31b6196874098bb52144674c4f9932158a625d26710cd30e629c9290986b447c79d4c318a720cec18d911298570cb46154c2586fe33bc8eb8c2493b702b44ed8e0728fd30961bf82dd184930ae9a88740985314e419d9112984b155c0368775065a458c01185530252116422b868d09fe106c2e9874126a20a9c8cd8159078624ec1df88f293b73ec47168fbf1efa06ac4ed4b6784763f0c7168fa11f7e3b247be83f3044a06ac5b34c21a8b61592141c5570505300e0ab8c02983b3cfc1518d79193a06ac6a24c0b8a12144c2294c098a3e2712602c46d15b52c760ab815b249528d6068869582821dd2011c55700460a0a14ec51d13750a0e1bf814a830f0a1434a402987e6))) (q (ReplayFast.packedGroup 6 0x54c0aa87868b7309248e245b3871a0e2c204457f871a0e2c1fb83e51fb90e7624d839c88eb3f1c25e8f1485870b0c44942a78aee15fc32b420b8b3217ba103c3230c3e147c39540f38bda179c58c407180e22e4c2f38b8480e317a42f68c50806f175c43d4015806e464c00a91b90a02143c15384ab240237646b84037841600548c9915d006e01c48ef8ddb0f26378a038c015232601c201bd193002a4574105803700e336dc3c98d6c806f00540798157002a16e45c18d45002a28f48c991b908ea055c2dc8b830bbe00dc31582a7041616f4103804f0b6601c48ce8885224518ae105919301ce35f43eb8cca8b67464c0168cc50fae341a23ac4751939167626486fc8417082c23a8ddb181511d600a80f39bb203cc900420b8c1e005451e85df0416102e1e2840e841700548c985130a02143c79881bb0892430c3ef40f3802a16e402285010a1e2d7a01bc31106260c2460e4015a326005401b91d10d5a00548ef8d7902ae005401b8b830b6e464c2588d85058e1c0c6c4403781e635a46d5820b040e00dc00a91df01e635e433c917f215622046e540f3841600548ef80371b56081c2058d9d00621674213913310562134079871d0e3e11d423b85570ce236bc6f640f3802a477c01b8dab195603940738cf101e63352205c20b006e36ac65582070cf2102c6a481ab1afe21fc3ee85b3085633340798ce91aaa368a2d9c01523be32ac10391930c55102e6d5820b0cf200dc103917f215622046bf8d991ac21c246a9420b881637c42058d7d081600541058d5b2326165e35691d08417102c6d5820b1b4210a466c801523be378c01b80311956081c0d591d919ea03cc6be440b841636ac65591930fae459c20584291995102e655877e841700548ef8411002a477c01b8cab040e464c2898b7f0416459c6f181ab1ab647442ed806104662772105c01523be00dc0ab8d791afa06ac2d98b831a890056655915d002a320c6db4015a2ba364c00a8db30b2e36ac01b840b070632ac103871d084e45fc623898d104e36646dd8db90c0e16fc9f14015806e45746c980311b56081c3318db70b3a109c899882b111600540f48db90cea082a00ad15d1b2636ac3318db7084e00dc01882070b3a44cc41385ad0706464c391872102ae48448e180150b1e36f41538dba8cc745748ef8cab0cc61a046df4037806e45748ee4037a2ba00dc6514c83a2ce35b201bccab006e32cc8b38c9c8eff459c6b446ad8466323a01bc037196d18ae2088b7e806f36ac10391930c0e19d46578ca10b2616fc2138c9d23c6320c01b88271056222c426862b2332321c3568c9504664742356cca1070605443bf86ad1b3232e28ccc6752331478e65580f3191d47768ef8ca29b7b16f42e885d51b7236f46a586070d2e05443bf4dcb9afe35126d5d15d1b56477c6e38d991b961c246e146638e461c7433151af868a147c22851998856038c23b51678e461c742d982090cb545761dd8c0a9b3316dc6cc513d8e421c7c2ec82c70df536be1c087769b331c8438e93b50d99081e1ea8d99040e3cc46d74caba326144c28084450fae110a103d13d07aa464c301915d235e081c6cc8d6d22ce329c1ee8caaa2cf0f841f28dc2a2bb464c289850122ba22cc222515d8a2614043248448a27b44f46cc9141995e36cc1f2915ca27b36646f4d141194e0f9c6d54d999b3247726edd1df1af137668c985130a021e4c85484489b3336648ef91671b3a464c1ea81bb1e6246e41538de90a1e1aac3ef4d99a2ce0fec6cc8ddb0e0646646ec4ddb8a120e340ab85010e46144c18985b9227a376a8eed1df236a32ba8b3d1dd22ce477e0ab85ad04c9459e8b38caea3bb0fcc1f78caaa2ff00c48bf4b838e461c841c68b82a3af1c8438f85d90df14756390871f277d46d665383f51955448e89185951b09448e6b883f9224617ba8c9c1c3232646648d1cd850e1235d28ccc7210e3a0a9c9375193838e070c6bc516585ba346a132c7230e420e3413240f38082081c0799164a31f0e3489e4839907247a2662c02b005a33128c3c02b01ce01c28b3c3f11ba545766e983e7195536be8ae8cab1b5e0f6c6cc515da2ba32841f28d92a2bb0f641f88ca2a29b35c41fa8d74a253360433b8d70a24719dc6c04a3d8e461c840ab838b0b72163a48cc4650c3a2462517d123147a18a451751238c42187c518462f8cea181c0f6862e98130cec28f8c08a22b137c28d8ce2a1ff19943d150eb867214ec88950e38646187c48c50cf86a250d2862c41521c5430e1539410a17b135c8085005a06239bc1f29004a16742cc85e900107c2404285ec3e507ee3fea859ce611cb20f7472650a9840e22ca2e7c5cf229941b629186bd24f5411e19d853d25a62e5a62ec53918ba4a427c8c53b0ac6440c67c4f8d8a864962622c5050ad928966228a2508be28ba622c46d08ce31127c0c539189d287e2358471143d3de607b84469ecf0ca439d4d1d8632187c68e4dcd8a4e4162444d3130ca61c8c4444c09863a444467148d9a26e26122e3c31d0c3e49d467945a18f2a21b21dec6450eba1ce21bcc3290ed64caa14ec3790a3626f4604871d053a14647b389b70b4226bc5e68f0b0ca21d843b59179138e270c1cf89b909c6179c6e0900710660ef44df86df201d168628d89bd053a30247b389b706f21c7427281e91ef2) (q (ReplayFast.packedGroup 6 0x163a013c38b004d075e0e39498838b10ac0738476837b095411d41698a3e14e4228856105c6251a02dc51f0a72367a028c5090e3e143c8ea859c809b19748b984a8807b169c3408654803b1c648a49186800f007400a871f038a001c2cc8593037a349c41b8d34800f016c00e803d02d2071424a804d000e013c155801500a2075c43f88852262467410591f71a75082e02780150e3e475437e84b30b9e47dc69441d78b861c7438f85ef0ce21dcc1be912880a3071400e803d061a05a402d8495009a001c2e180150e3a1c7c02888810bde19c4370877317120df40e540518416075c0e2801d007a05a402d8495009a001c2e1815100a2481a105c03d02d2071402d8495009a1c7c370899683af00f40e2805b092a1b6c02641d3a2760d8a028c01d007a0c340b481c500b612540268007055e0acc00a87130e3a1c7c3708c5b1712072c1be8c27063a0d8c40c881b20aa01445d7824304b62f8462c81d70cc231fc0df405183a6185463281be800f0aac24a80150e3a1c7c6918d4f1aba35140a78599005e19dc28085bf06fa082c00380511102220c6a587db109a475443c8d6303d21b6c90386071ab61a1432c87770842155c2394495802a06ac0d68d22809b016c0e28169003a00f400a871d0e3e01346c08d371aba0df42e1804f031a1f743b9887f0ce2082a026c05b038a05a400e80150e3a1c7c2df804d009e063424a87dd1a4e000c43f837d0cee35fc3b986851a6901360e2805b02d200f46a78501009a343a280c0151a4600bc2df8677233e082a24ac5bf031a1f7443f871d0e3e082c3388677106235c202dc1c502d200f400a8ca7192a32dc64886770b3206a402d8ca3092a015c6464495802a32440d485c3041621fc3ee818d0556475465e91a7191907161868caf061a35e400e837d0e3a1c7c3b9830d1af2371c00e803d1bca00546988d57034e05a401791d919e203d428985010d0a378c533825b038a335422480e7085607b44f541c58a2614048bb81c5015905a61868168873b31e440d41bd802a16642ca8d3882d305a46e38dd307ee32ba0b4d1b507f20fec6e1403d861a00f40b491291af100f6186803d02d306f4605403d98160054693814f1b0235e42df85991ae20e740ac871d170612540d2820b193a22043ed803d005e05a46b485b50b6236146be868d0c0e315c4ca9354807b00546938599007a42642138d7d0b5e468a24ac061115e1424287888d099506f60de8596873b0e740de85971bd245021ced14d1af10c361c5801d0e461c8418681590baa070489e858f0c06264c8cd85910b561a1c00a8d711a4e36046be8d691b0a36240a7803d0c0e109c1c185c50d2e217486c839d1a010c3600e8c0b0ba6144c280850f061a480c30189932336129c22186871aea35c46be8d691b0a109c1f4849518810c360e481a5002a35d46a28d711a4e360464e85c907ee00bc8ec8ce500be229c00a8d27005e013c284850f099645fc15592e500e501de00a8d451a4e069c64e401d9816005469e801d00ee37b40d68cbe80ef00740d280771bee174c8cd8df50e0a377a00ecddf00ee37dc2848309061a143c00e8da91a3e132c25c88af1aca0b3415a8c0d07e232fa00ec077003a176c2e98df71bda359468f84b9056a1f8c685401d80ee37dc00e87071bd9007603b87230e42142428785ab003a132c1e940778e421c7c2eb8d1f232637b489e917f0df2359425980571b9e01dc16b920280ef0aac6ef80151a7a36a42d280771a15373e6ef8cbf07ee373a8c9ccbf1a3e377c00a8d3d005e06b402683fb00e61e743ee913d23aa359415592faa2ff1c8438f9386a0a343b48289146a2cf1f6410a515d879a08c2899c6590b621112755c16103e90b9e1c5809b05cd1f661c587d900b110b6755842d1d42109c74d442d885610b47f04eaba0123aac2148feaa2472a1c3108b06a1ff0b941b250c7867207e27a6c3191e9942ae18c911ca1371b7c948508788e23082837c51f19b13f5623885649ec3076c123823c9be3219c2b24deb8a7235aa6edc4711bb30d1487f4dcb9da2431c7ea4dbf869609148474dbd8a721f5a6ddc5b3244536e63b08f609b6f1b7c7c84db3a54e069c0d68f989b5f209426c92469b57033411d4da383da3ed2161ce59034e3e3a11ac2350585367e3c7872a9a930c446a44d9d9bd6000a6ccd08710e1364e05993209adb058473d4d6181ea03c402c4d5381664cc26a4c01504292cce1a38b329a0f4bc49774cf587023ec2676c5310ca933a618e8dd699b30c7488e4ccd863233b46f34ccb8a3e0c748754cc58a3e289618e86d4943f28942328a1e997321144364cab8d6a1b5c46c4ca180da42e2643c75d269d320e35c906e98a30cbc323873a988f0cbc9244c1d8a5e2e4e3b5864725912dfe3238d9e96bf418c98f4b198d6649ea51ec7790015263613b86e30571244e2a784c891273f9c2168ea691170d14599482b86761142413c86920aa34ba3ebc4670ac516ce881855c871716cc1c547938a56151c3af856c8eff091484d438b8716244a23ac4751f511ab62a184c88cc714ac2bfc5430ad90e36a2788c0871715fc1c6838b0cc638f472383d71c9d198e1c6838b0cc60f841f68fde8cc70e341c58fe107b63fca315d45b1c1915fe2bf838d071618ac71c83dd1c7518ae1f483d91c8915fe1f8857e8b7b) (ReplayFast.packedGroup 6 0x1b5c370892312e925263af814312921da406f8d4f194632f26a7c75f126e32f443a815902ba33e436b86e1120a248e1a882cc9203242c48089231dde24da65fc15b02ae0ca4109834892c704a438e8cbe91c3258c4708987128241344c548eb80ca25a2472c8eb0a7625a447288e092d3119c238899891d723ac4b18d4511c123ae29d88e51a8a25a46a5896491cb23ac4728d4ba8b634326a2cb77017641da2b8c0bb28ad0dce17c815b02ae15cc07a813f048e09641b9857106aa34f60a387788ea3150443a8d6a8ae316242be835d0ea2116420a86530e5e15c417046f98df20b32680d2c70ad915c60ae81570ae132ae2a38d3c98671d8c7a5493f8a8e4b6a499c819209e34d248ec933127e241418e85850b1a247449186ff11c62064827904b1bce33dc47790b1126d236629186b309aa236248ec933127e3404494851f1956147c482815d02ae351435586b3123a0aa419588f90906241419a87df186624526a2c31d20ca524a680c93f126616142be81590b1a055c2a18d010a4614946a2891d122a1b3c2419259235a4fcc16e91d5233623cc41488329a0324fc4828933066a3404355927a9a03373458c891c995724fc4828933063a24048328824927f24cc2be858d1956248c49f88ef06720b4436789011a0234e4494927b1a8b148c6e6891c9a73147c5afc31d16be209249fccab124624cc0a1893f05a224a449b89010a3e0cec680927a995724cc0ac815d1a7223bc0a1835305a224a416689010a3e13646554d3992660b444808d011a7224a416b88f3063a05640ae8eef263e24dc40d881d0a8e0d5482a8791059a1ca436b85250e1624542f4892f1a7b1d8c6684d398a3e524c4acd0a51c192546269911c91bf1e645cb437786ee15f42c688df05ba1b3a058c1290161237e16b88df12a22562632c11718c92566477890512460b744c6890091bf256446f83769a6b4fe499848df8e3a15f40ac8013003616340ab82d705ba1b4c0e5852f090612a446f91d30a9620cc6b0806491bf16142c6925911be13324acc03d11a90dde1bb8951807a04fc46a493f86a605640ae895086ef0ddc01e82d705ba24fa1dec531077924fe49f8d351a722564480893f120a23bc4c68929124614ec1b28821108e34ec48e852f20b134ee26f88309a6b34d469cc14711a934de82a92ce927f0ce419a893e9a6b256449983651036415448092cf125134c628f85609a5308947bd495986320c6c4ac4cf18c1e35ea01ec2dd007925e63868973a4c20da24b0c51f24f502c638f835b210100f61a4890b02b2055c16b81cb0162037c0098021014e177c2c4890511f22404494942d197a206440e879112c2024c48a87e31a9a351c49b8793007925860ac81571cf63a1473a8e79056a0a5438549559d223a5c25c8e78816305640ab82d70692072c2ef80df19e206942c2815b0b1a05742ab814b06d2206440e904b0f22241491189370e3e0d6c2aa899b062a0cc405893610dfe248c37184d91f8d02c6480857d02b21634369891d0d723e0c78d8ef31f8a38cc38582b50972138c05848df8a9a1bea1bbc34912150d361b292610e1d0d2616d8377069a23bc1bb834b06920d3c46f897312c225e44b58d2905be2552694c15902ae060c0b08f2e9a4f3b1476782b51d79237e69483770692240448281450e2e048c1bb833304ee34c43e491471a4e237a698c377066631e447c4d2986ee0d2c47e4d2784ee048c38b8c790f92451c0a288d4933f25cc35c899e86ef0ddc1bf8d8e9a4705640ab8d791a4e06a46a24d0f8e9219d42b1437786ee343a68fc15902ae3a146fc81a71cf5343e0ad815d062a05146784d0b9e8a3e0c0d38e329a031ad44994cf18026006c01080a700b133960ad815d064e300c5ba831499ab19441978c02997f0d341949080997b050c477494986720cec4a44cb791f2024c48a4caf802600840538bcd2819329e0a4890a8827104c4ba4ca3925e24dc46a904d11f92dfe1248b7e993b2064272908a992b1de48564c918dea3d5a283c63319221d6427d8507215a0bf43064c9185f20c1485684ff0c1932362848f0e99171bc44424a2f8d924162507c093151927be51d86e1141d27b651789eb13da18744f749d9896236fa067c11713b102a611e93ed019d005e00b800d015131fe2a583c30da1319626a93aa98b70ce49978c9883c7078c74a4c5989ae11b42b24c578a3a0ce4619c629132d309e9e78d19103130363da80ec981714dc4184be188ce15925c4c48b09952e0e37886eb04152dde29d8c98932f0c7493b478f8a72146c3c78d2e928f0e5421748858a9a1d4a441c52b099d160e35a88d8803b0fb400e420f805e069c02785830319080e101820f062922062e886a504150e668a2839890ff00c41f6804f264521e62238d1b000520de18e931e9063146c2b047e3a09e4cc43edc0b31aa1157e29d8c330abd1c662a8841b08b11c4e37f82810df11b6e2da874087170e2c867417b871605ea2e7c38b16ed0e3e1c5838e8ab70e2c2ad45c387164ce22cec38b256516661c594368b2f0e2c9f34595871649522c8c38b26f5034e1c580d28b1f0e2c8d040cf8716033a22ec38b08b914261c5909e8a030e2c645449587164a4a23bc38b260d11ce1c5931686fb0e2c982430d87164a0a171c38b22a90ace1c59116855f0e2c884420b8716)))) (q (q (ReplayFast.packedGroup 6 0x14744858371125e119487588ee8ae706e44af877886e70dcc6ad815b02ae0cbc2b943739ab616242be865704b223ca120cd5b01ea06940dc89571ab60e041b9826d048234f21b9c9571ab606e41c0882902b605741b981ff1ab9257e0a38d5a905306940ac815704ae20a24abc1a5037216142be815902ae17f46ba42c382b236220dcc1b901ee356a0dcc1b91b2a363c6bc94190f8506e60108d5b04c2004c05781b91b2a363c6ad825502b2004c0ab8d791aea115c6c291d312ae0b0c6d141b99ab609a40dc87691ab906e66ad86851b1e506407b87c30d0e055c6ca81591052465c647826904c2099c009801b004a008470b892912be008c3ae82e112021ccc25581b9131d24062be815b0b1a45c43a086d3284224024afc9290eea01b41988d6905c1255e0ac81571d863cdc6be822512c90b0e6ad81591b0a35e407b826104aa037c161895f1aca35fc4ab495f834e0fdc7cd895f1f11368e0ac81571f263db40d38e609b3f14944cb4d959ab6099c4794d8f81ea356a6c4cf9b1f1e3a240f6842b12b936160ac81571f3a3ddc0d38e6c9b030c8c4388629248135fe70281ed1cd535f60018e8308563dd26bcc15902ae1a143418d759b664a9c79b81ab1ee509060ac815b06b209026b8c53b1a9d35a638f83552101329e48e8ca69acb05647128e0b044a39b26b1c5270ad9357648e890a9ab70dec46ac90b11aa24726abc6b524f5353e23890e29a93147c9238d2e85030cac1404ceba45e38820b7c16f24c5235601e88d499cb14c43a04cbfa5a21d4a65ec0fd00a61df2060c05300f603023d2c72f0f4932de14392ca930701844c1495f884e257c33a9104995f20cc457410d81fa043245dc8bb0ad9328e24290c4993b092483f48398a3e1ad489b88248fab16a42d387388c5f0b5437e4031806220e20b3c42b0b3e059c3ea862e98cb0c8ca41872a97470ce46798c9d0b8d2e26095830d19b52e1e8dc844696ff0d447b04a69a8b61582531c54d28651efe6ea851b0f7e29aa4d3cda31d1d1efe1af87be82370c6408d49638632258a2cbc3510b2d080e19e9268802b005410149a1867e31924c5c5392135261e0598e068e970d443a54983802a46ea209c261082515fe293857e92ff149c26745078eba141a440c15d110125ee2a78b8892ef16a48ba4311860a0c42180c3011a9125d631e906a85270c7c149496f82a24a5a4b5c71d21b525a61a8927892cf152c9b04963866a4d6a2cbd3ed0b2d16562a58594929b0d6488541fd9ae607f24a4c5a717451d2e126874a92830c649144937846601922ccc3550b3111761918da6854700541514311862211723dfc339042213943df8819209e412c09a8937016629b4710933314e91efe19c87bf1e161b24a1c8a60926f0ce4272813504221c744798497053a02cc22ac83308aa04b409583cf05ce009c1d5912e83c7153488081e3170524ce2a68db885130a2435448f988da11c45c344978a3a29a4499849711f208441bc80df0e3a155c98a883291f323e4536449791f229b406f812f0aae29c4238814b0a9624cc24182111b7229d497b8d19092e37c2499c51b14d523e628e8a690a3623e45354923a47e440c71048fd8eba4caa47cc21111f219141bc8211280629945308eef14ea1d74a2148f9842200f428c88f9065239f45388471247e219c827904b1bce298c7108a750ec242b431c8c8c91f3084428c88f90ca223f47458a6491fb11b42388def170d23e653887bf08e22084475c847247d1efe52e8b8114c9168e1978651248504ee197813a8827028c9b541ff8e3a07fa1bac3590629025e499931e806b00d404b912c86e30c6c47c429b8b4a21fa107c5cd056a168c10742578b0a15f42fe423799ca0d22110c277053504ee3238c0281630cbc5bf403d846e037c38e803d065e02c4840931519ca0e0412b87be8163037c058837106ea32bc65f40b1866602c401e832f02b6055c209835706a604ec09c8221124623ac4a0821b0c1e24bc49b88fd128714e46ca4941882604e4058813b124608dc06f8779195d248e01e832f02b6055c323821b01be0194a064221846e260c05c896f0632259c4bb8361103209dc05889a70dc20882470c0bb28d902c601e832f0e3a02c41a7876105be42043dfd12b11e502c601e832f0162104a249c96f128625dc4c689a0807b037c0098021014e00f211fc15902ae4eb201ec03d0a6210542228237007a105406f87bf262a1c742be8013047e20cc9c983b6847f00f4298823f0aa6037c11b87bf262a1c7420a85170b0a006c012858d091e446c1e988b4847f1efc209403d81be1c742c4857d007a08fc1c0832912c60dc484085032592195c129849319d508fe209823f06b623843ae90b891c3104c06f803d19de09ba209c23721a908fe49188e1007a1c74094823f049e0d5c4b49081062e245428e890b185224da11fc91511f208fc18d890a847f119c485851d082608fc49b4923807a08dc06f814b01be33bc13548e1846e24a201ec03d196e347c47947bf86f632fa11bc2371105104e19d833712d508de0a185690ebe1db43b480df0b0a16344a48987131625041a388e1124633e469588cf01661f3c11b86fb082646b4996897f078625ec23784e1201d08de38e857d02b2056c0ae815706a20b3411b840d05ae1efc4a6832f10520c52491c15902ba) (q (ReplayFast.packedGroup 6 0xe0c1c48385070e244448f893908c2148438b880f1022233c41e8841258210bc33984e107f920b631d82ae8b1f163c18e859d07060e1c48889171bae1874230921c8b3b050c2ce88f090530cec3f046cf8d9e45e23f0c389070a14f436f93dd24bd1f4e1e1938a8f430f0c489478d8d561cac30791e48d9f1cbc256459d8b3a1e4c36789388e671f8c08446f9828e235a367c59d0a56133c3b681af0cab249448693411dde241c1688902835f4d1c05981af1a55173e03c93928b5f18744cb459d926a15f418e85af20a6167405985251aa2245a2d7c4e50afa0ce42d78b19123d16be29f8535124a0f0c92c45a5a09e16622cec31d0e2a048c1c483871022166640c931e8b2b1bd426643a587060e1449c89250b221c7c2418dad1fbe131c28b83a508360aba2c8c3c31249163e29289168b1b0e0c1c485898d66148c42a8c8889f3237c27c45858dc60cfc08b8cce8afb0524486447788ee216c71045738a9e49622adc5510eb50a8e10082a283a70cec38b81cf0636074a284d48b18cd125616392fc89270cf4957447789ce139436f84be88e718e400d445580be229a21ec52b0e8110a61218c92884f14e429d8b50877f15942b185390a76137c5a8438f8c921dfa1c5c51d1b790df613086470d1d0dde181908286e747c422b43719042211c40c904b067614e428f8d0f1af50dbe1ac8247211d0d2630e8d9e861b151444a42e78b5e182400d400180022e220f1c00103c50b0e00084548567000464642af80022e0a14dc00105cd00de000803684cb00041c542638002099212bc0010b9d08fe000838e846f00042ad420b800241c2102c0010b390716000918e837300042cc41b7800216520bdc0010b21034e00080d282bb00042c74159800214220abc00112d505360008cde8277000424a410d800211da057c00108e501de000837c80ab0004186403d800221ea013c0010565008600082ae803700041054013804e0006000801b11a900060a389290026015400081a5007a008c12b40138026006e02a8001034a006c2c28349064e008460189931a45004e2be858d00261b3c03b8001003605640ab898902f6342a01ec001003605640ab8f3e8043015400d836f046d004e00081a5003605640ab801304ae3cfa009c01b02ae000403b80550ed625b409d895b02c23ba40ac8f2f034a00f446986710b0a15f4009814d0b1a008479f8e1313261804027802d1e8236747a183d500de181c2e487a10f4e213465a8f450da6071483e80af1a3d01de02a8001034a055c0ac801b1e7e095c03b8769123901de1af8d5d00aa0da440c904b021a055c0ac801b0002069479f825706be0b842c289930eba01dc685815d1252267c3828c3882bb16140ac858d02ba14bc255874109060be437c407786be015400081a502ae056400d8f3f04ae1d742c282e1132620b403b87330e6224020adc16118a90436000801b02b2055c1df40558002006c11f4001803616340ab88f300aa000416e815b282a3f6477b8f491e3a3f2401cc499007204320adc8f30002015400d83770b0a15f40ac8157007a04ec2fd83d51dee3d247c38f1d1f9238dc01c8057228606dc3dd8fae80ab23cc00d82048003098c00d88f306ee00041978d5c8003098c0dc801b11e60ddc601860f031600048b190808003006c0ab815b11e60ddc10980871806098c0dc85850afa05640e5868125e617ec3bc877b07aa0d643a7803d19aa1cbc14d80f100aa006c0ac81571a4e0b0c00083731fa63eec7a383711c69000600d815902ae3cbc70e8f8300021f4c3c643738036055c15a8f131e12383c78c837180724762161c01b02b23bb477a82b51dcd0a6e13181b911d2239446d426385be23ca120c319185106e600d815702b623cc1bb8ca7065e084c66a8147281906de00d88f306ee07a40ab8e371e9206dc7d2417b8d6a25b202ac2d7120900d60368f4a804b073c9e3401d860e142c3ac401b9ab616242be81b904820dcc07b80f50ae6098c12c824d003600742148656803b356c06f815902ae111c2d28025133225f44ae896506360cdc1b388190ff200d47cd801d1ee900d60e7861b0cea08a401a81ed1c3621fc7a740359d06381414d8e9c804b111c0ab8d7d0586007421584271d3900767718e6b1d6e3fc402a801c80370094009857d00360dcc1dc897f0372356c2b9825904c624a409f8370804b245400dcd5b0ae603dc00d87c30a62356c1318d5c8037356c2b982590afa16240dc8655087a03d4126803504c603dc1b982410036115c20a80df02b2446c20280251c4a3814705807b0fc239b2012c0250b1a31fc247871d082a037c2be817b028e145c2a8855309260be41ae873d059e1b4a249c71d02b2420419682d70002124c3ce893b0fba3e4c77090291aaa40ba0bdc50b00c9006e6ad841501ea161400d89dc806b356c07a85890b0a15f400d858d07aa00d40bd841513b900d66ad857304b203d407b8373048206e406f85890afa00d47bc842999da434201ac5890afa055c32b85a508523fc47698f4f1d3a167c0f6842b00f600d2214c15707da386c7028d7f085225722d2cea700063b6c7f3901d00f616940f6889300690fce9778d0720320fcc72c4573848223ca1b9c38106e610540dc8d8f08b235442a8877886e70e046ae8d5b0ae61d7c0dc824106e624a409f891506e3) (ReplayFast.packedGroup 6 0x1eb43d7904f108648cc64c49258c92489a48ed0550e2a50bc48e9134923f0c7419b836110361c542e3861f039e347448ec4ed0525245e28e8c30922b0564858491186b6147c40d90551942241a486c27728bd1c4e8a587128fcf11c42338c628f470c8448c478d8f1a1ca2395c0cb06460d1c28f85630f46219c434904b20aa33e439a872b0d2e17142cd86150fcd242e2388cba920f20945574905a0964562481c011091d2406235938491f70ceca0b48f58ef22f321b8c37121d923ce91a90a51a7523c619b911291bb191c2a9871d02523c2c298822b082a237489385b521f6029411f83b7078a22d2360cc510c8e4e9c360823f0be21a22477c76723090ac61a387170246413c82582b1037d203690d92128d63032c2a0834706320d9c40c904b0e921d1c2e289611af60dc435886bb101923b61b88b9691d31d7462347a189061e82473c5b50761237e29780270e71236e043860f0f85235e19d93d91ad52356043822a91a70ca43b0873c913b105488d47598e3e1d6400e82f902ae145c304c6092159214620d863b113920461d5817a8fd71c1439443ff8a5a2142065c3ff019624aa34dc3c3082a4e422e7c77b00150bae17594568b2341cc110458d81b6266a065c0cb09c6137c26c8911123e24942c8848316cd0e9697e8da487130f0c3a386d70b9d0e1e1e78b66870b187c63243838d6a252a178c3c5015d0bae0598c7e85d31a6c43840cb870a24941ff892b0196147428d851f122e247c49a871d0705081606682c28197081448683ff1256032c29c871707120e1c8d281230b1908161ff892b019614e438b8389070e0cec8d282e92239032e1c2892507fe24ac1c483871272153406588f1024614ec102890d05d60bc449a87611bba4692178c939070a24942a68205121a0bac1ff892b019623c429d88d485d70ffc495851f1b7224d2102c3ff125624e406588f10a760e1449282eb12620e9449a875d21720be42838c8b11fa081415082f0874b14ec3f542eb9272032c478833907fe24ac29d83a50aca219c439904f0f3204d405982eb210e235a175c0cb11e20ffc49583390a761c7c1c2892506ce0bac469851d0a36245c161891e874b24e406588f1070a24942a683ff125611942358917122231fc05994530a32146c1d2891e81970e14492854d07fe24ac0a0890d11b62044498847108ca11ac46b89171222032c2c886d090230d6c1ff892b102231dc650881b126a34dc48148db828224341ff8c211255204663b8745126a241c18e88e28fc30d6c7b14385902224341c2858d828223c21c2c58d07fe24ac29b8123070a24e43f091a8870b048c408890d0b1a0ffc495853707120e141c38561234a219c38a8857126a2df43b086d7102220d448648118b1a0ffc495853705e1163646f890d11b6235c259858d102204fc478481187fe24ac46f890d0a3a146c48f89170a3e24d4408853706724c7c40c904f026a2396059933291bf236c0a288d691b70ffc495851f126a236c486851d122e0de4498847107120e1446f8b7d10b221ac2b248df87fe24ac28f89350dbe20a449c48db87fe24ac1c283890212215c5be88db210e24c246dc6d707fe24ac28f89350a3a245c259858d11fa1d7417c875491ab1c5446947eb82460e1c1c487150a3e1fac4348d3091a70e241c381232349204618c831b1206215447d42f187120e1c2b082f110ce0bac174881090ff147c4ac882490f721ec86242f38d563c2a178c389070e447417882f3234921ee243815c905315446dc42bb83060aea3f0c389070e1c5c29e88108afb1d7c8c243ff87fe15f22cec3290c7200822c6c9391052249227cd3970bf50ffe2ce83ff12210e0e1c1883287ff050c47884f9122e15142ce852907fe35343b480070fc2214448f84e10b191f861ff8d4d0ec624e419c87e112490ffe1ff893090a310548e08483025a04ac37c83cf24b11be600983ab09510e0e095812d07060e146d68d97079e0eac00943ff89f2245c37c812f07fe207c1b443ff88de037c20a85290b3a001c2f3854507060e1441f879507fa0ffc33f84db10a201ac3078925238223d46a38a232396090c6b7485b8fc6425242ac6c91e15210641982c30192358234ac04320b9163e25c8cf889f3163c49884f90a8e10842ce876325ae21047a58cc110aa1e4c2bf8147053e24d41d9869510a241d44c8485189c2247a34ac3830d2a3f842318910908313e42ce85498ec6151c83c8cc10ada12ec2eb92dc89f3163c428852709f2152442089a88a9313e4428858f0b3a0cec2a4885b132a251443d87e11346120c43f940312e2150c449c319184d21fe3978dcc90f7216c27c88510b1e15fc43789a31dde25c242dc4f910a2149c420c769099d152627c88510a4e15242b6876910811f8626d87e089f3050c1c48387126a1c54292893911e2048c2a084f890a3050c428891f0b3a13844884851923e16744888939028e23c4290871707060e241c283870246150440887eb107a2144464849d19f21c0c1fe846311ad215619b8339127916362c689349083163c498480f8d6a149493d469591ce1634476465587660ec400686948b1f1954210858e8cab050c478458f8b1e245c407893510821514293835f0caa120c5178d1912062064970480f901e150449a88418f2624e2407c80f0f2624d2407c1230b3a))) (q (ReplayFast.packedGroup 6 0x242e1e5840891c31ae4337d22d2445188e408891101da0ca4311864718a2238416a866f193a430c058466f8c462174485866f137d242e48880ed172613ec6dc48e185be03b2337cb0514a62a6c0da93d48c4720444888bcd0d4a03b44df885d0c4620448c2885d0aae20444df8911179a19bc3528a530d2e2a6a311c5571216188a42ec14101d9204648880ed0eda2bfc48880ed137e1dac3b08b0105aa11c437e81b507023eea16cc36d05b248323f3c159139d19be33787e718e907669e4917881db244407681d90f5b1da444141d981da076456888e112221e4c582873314a50e3e27086b90e210bde1e2899c83b32c0457589bf122203b4568838f0f5a0cec49087430e2e11a410f814314a6048c1b48819103e413c82587952662501467c85e3016602dc05a86d7036a1b6437082d10fee2abc96086dd0cbe0bdc42e881314da1f1492e811d0c4207623d6c7ad230a2c123d6c75f1609065e0cb9084871f2c0457589bf122203b449d838f10222a6a1c7c941160a2b4449a89bf08d22444076852b071e0cbc94689211536294c8568ac10176183c3d649419e962c121c7c26f071d24ee3af8a9b160a20469c0814314a51eb6a2b836909ca206440f87ad209e1ec43ca808b012204c40878810927300641e941d983b209e40df48e1828603b60768afe8d43106c0134485997210ca076c14b0d4203b424289110c8a14c43e1855322f2231e021917700c9212626f911c8d4303b4488848515a226fc350835702951a8635088dd0a722a6c2b88a528d430cbc47e8b0486af3c2c05885b7065e191464e804103b604a40548357239207fc66e86a112ea006a242cad1090a26fc35288c71625121656880ed1222121499f8b04890b26fc4888849090a231e2338aea909331dc58240ed81da2bfa3d9c55106b604a438e8cb1218a0294243817a81db2c040768911137e11c456887b3150a2c1419d8c3119e6146c3528819103e208457a841520961e544238c391faa1c1c271867f15be183c87047b391ea1eca3fbc319155d1ece23886a516262c120fac61b02ca07d2308c16302ca1e22076d245137e25c45808ad101da24444df814b0c2214c40948a8515360cdc6798821108e3f5426f8af51e9614d43674611950a10d457540ed95a226fc48880ed1536294c29d8570890b1a9454d88e114a503b60768cb1010e266c05987b281db03b457542219d7e2562076d45b1faa138c26f8af5153614bc197892115be121455783691032206c40f881d0ffe1ec43ca87910f5218442f0899b0fee02cc5368c8101da022c0488ebf04420b5c56047f78bd24974954870a84432504101839b12b21e9c07e895704411216297933d28061b24326863b095a12ac1d3848502ba006c46385d7216110d618d84710a3a024c310893b1a1a13bc21a88490f321fdc49c493b863621a443987ef0f3224e60fb82ef19e507de049862103ed1a9628e8aea8cf7193431d801a8bc7178c30c867e8c231984308867a85970b2c35293f0922305f4581481181da19fc92e8ebf0bce25623ebcb77209e219c29d851d0fad05f60be81491021216e2bd90e4902305f4408891115a224e418e814312b62c1442d8a529273087c0a1892114a62c143098aea9223050c568893f063a24445298f57061a0ce46a8805f0bae0f4c1b380b31036280c82a84e519121e3457a49119602294c575890786720d2245dc7a90e152046568881102fa26fc483817d137e2a6c19b8763063a30cc5298c5b09ca41d493d8af50d56149c45d4907828624ec54d481182fa2b445808811063a26fc0a1893506ce206c40f90550f6214a454d8a53191202ec49c841515ea183c22490e1010e2b7c23780ea9023050c49a834915d505f6408835f02f920460a58cef15fe05f4408814b120e0c741b38819209625844888b050a7230243828746920f0cdc54d4811829626fc3bd851f1e96188a3f9c945056d1f1e25685358e3e1554862848706b620420bec7c715a22bfc4be89bf02fa241c233846d04a6050429a834b2766147c5298a85160a2bac56f8323082a23cc57a90e10f1a446c30788b7117e021c64287f321b90e3e4df80ad0f363a620bec97d137e0b6c483846703b60c9c1298aeb0c920e3c10a80a50d1a05f46df490785b6050448345358a6a360c3b292d692fb2bfc4df814105b625c4483c51f14a63ccc483497188e22c023c4c78910b9242e5808a5312162c124b7c359194125b628f8563214a21c23e3cad102822bfc16d89bf0a3e2a6c52987c7155d25ae3c68ade8f8f1f1c5bb41b5836a2c124b2c5e90e21188e580862316090ea61d4917892bf0c8c479479b95d6024c54246978a761e6c5bb466f88e23182311caff1bb62a6a09ec0b30279184e2a083390692149418e899724f60d9c31186131032412c94892c10b8a1a5c2b7c66f0ade204a4aec72121e1256e19d833916a9240e48183b68197032c65e40c1819603024acc0cb220d255e0658cb4928b032c4b7478b81961e2a3bec0cb0ef9204e065881290bb032c42e493d8196481a2bac0cb0ae91e2606587888f07032c3c1493b94a641445824939863a02ec94a493586720cdc59349318bce1c3a497cd4724fe434a22ec1cf08b902a61ab864903b609242dc8301014a0354054492ba0ee4cc2494c3550ec642e23d7d197090e034a3d6c0bb01d6) (q (ReplayFast.packedGroup 6 0x120c002854b0aae1dd48c49259079a160c489c6ef047e04ec34493b7283d160e24191890dae001c094883326e2155c4ed891304b61a3c3078d7b0b063ef24cacfbd1da2039471b48ab89c6284a3d5c00521621bc4375823f0e8a2c9c29982e08b07119c284453384b617d4346444389c62aa2004d0f90a661a6c002853311ba079c2c1800928fe21a445585610a72271c85889bd0dae110a2c1c0050a66237432e93710aae160c3ba87ab16de274c56547ab8aae1dd432e87ab132a40c435c86b515f5274e2369022932b2adc6048ab48f57138c57390690a7226545fa88f317e5160e002853311ba19749b890b10dae160c5b78c1f159611b4806458383ce1eac4e985830d7225e22c1c58315f5274e55a8aad0d6625e23d5c7ab132b0c640f38b4b066e0d9c40d9055132a13746978ae4932b209457d47ab9552137455645338aae14cc0a547818082456a299c533000a31dc3c087d3136e51fc15089c719c621cc3cc92e113651e063e980050a6631dc9b8878115b2307c4c4856510d21ee45538c1f05422b3c5498acb159a1ae40bc8395093a1b5c23e91888f0300142998c770f022cfc610478185422d0c2718ae704822aa2299c557029614cc1508f4b0f0200244e3881b10d214e44e98a370ac11e063e985330cba1e045b78c1f20611e0600293710a663d2c3c08b8320211e064ca87810f552e0e1508b4309c62b9c8348c288a67155c0a585570a66458c09487750fc242c4a4e938a940b262456584dd202127fe233869693c70d0c5164999937626ac4dc845f1a2e433244bc9db112e14e494888d10f323d4c1b24897940a27f4508889713c5244e3a689130a724a4446788d1108e1e643d5856292272a8c55b8a751592225e0c1811a90a30c7458847e586d242823e2cb9713891eae2ab84670a1243b45ed47818a72079c41088470ac636f460245cd845e4cc2002c557000a120c3c085cd0786244c0a545cd8906152c2ab8007262a49641e685cd0f2f14bc39885168b9b155c2a5800707fe052c92c8f4b0906462436b8cef17da287c3a6862d0b9a1eec84484ac8f03155c3bc877b22c61a7c0a547318a5e106c368c027095518c6197852f0906152c37586f10cf62144318469f865e14bc241854b0252145c20d90b10dd61bc433d8631804e1d02316ca1f189d173680c83fb1cb100163e980048b370cdca1c4009a0aa27fc60189c4800b0014004947f17da2f3432e8a01206109f635c89b28013155c0a585570ef20014a3f800721621b5c375859b0aca287c9c5827d0011166e4358791137a110e92b89b2831b0c744e24009882a152c3bd92f30a62070c0bd40058aae052c2a5818d0992144428784fd000a110c4cc869b0011110e2a586d0801333bc2a5818d0992122426686d7000a00245e6844b0de2174422184e3200239841f39028831b155c0a583cf000a06341a0897b112e00141e7818d068225ec24583cd00123d2c3d586fa831b33bc1e183cd000a00245e6818d0dae09f4375844308da138c808444383ce2b9c221909708a2234460f879920d20d9a13ec3cd04f9112e27e863d014a1f0a221cae70a72425c3a3434182ba263a13ec63d014a111c4ba83ad00350636052854b1406132c244863d0f85002600284150a96155c8b187790ef61944785853123ea070c004818d099a1d3c0bd814a801310541e1800920ba110a0e1c12b27b50026052844b006e00220c6cf0b23ea4c0432880a5213a0eb401e86d30d3e131a039c46708e22bba002c7d30aae287c002814b19de3ef413882d70aae287c002814b19de40441508f4b00e61b5c03ac4e3189d01ce50f9011031a1332002c5570ef2001437a8009a162052a002c5570ef61c943bc8a1f000e07a4259814b262a04bc67787e12162494405986d70de21bac9c5867b089e131439880050aca3c8480590091f164034436859b02a2015c3d886071df2393c07e802d02321f043c087830c6218b40458c80800b138c60f80b320c20da43cb8819103e200c3d880eb00563afc0e182e1034a01cc3ce87a700ea001408c800904fa03f415b8eff1dfa3c0455486070b92255a0e1cf251e2647c40e181a51aee000a0c6c557143e052c7948cef025e12cc79d8f8f0682015c2e682b5000a1f143f2818d034a2e0a1a0c2a1189e13741a08afc989f2b9c29c9097189d0d0629c856310ce412c3a392910681263e4c7809d0025311e18c88f0984f103c20485ab07710dd638f81db06e9303619c9438980728044c246a98d5219ea5f8c5570ef62fb650f9010945b14ec5164b899d4a395c0708ed892b3000c0a7804b198e25625c1c2711f792df612d907919161bac09d823f0bea1a2a5b7d17b17e21acc5f64b5588e2119c6174b278c6e190c15790b0962711948754a1b86321b524ffca17143634bc4ff4a3789be2e5c50b4a0389fa471a4eeca1d147e322451c49d3a22a28da4d4c9d3139a32244ea4169935220ac50d816913fd26a650e8a3f0b0628124d1c4df13a517ce2f9823e8c7b193c31e801a931f263c009499f981a15921a0c345068126660ae848b105e2d9a4cac46d08ce31223dac5650f6a03ba4c8c4dd0ac905a635a8168931f0b8c87b498988da2dba354c4890d5125f626f8c5e92e31e6441b495b90e61e64a1c49458c8e32724a0c28703fd24ee0ed8249042524d628d851d1689) (ReplayFast.packedGroup 6 0x2cd63908ca287df0c641f7498386722cd24a2c32f128905f6392817c8c470014311442983b610a2106c20d130519f619a867c994f0ce498c4c9d81a22aaa64cc32f0c8e1d02595c33706760ce45954c9386361b524fec337067627f21b5c36b2445323e3ae8507065a318403b84fd0e7618fc08682af23f9323618e8af098eb23243e48cf92662319e36b80b3074931969a4813498c742d40864c61865a01dc39e4c5f8a3a2a5a627c0b308ae3cec6948fb6946f0cdca244a1d8c3a35ea50ac96d10e218a4277921893b30e4456b4999865a1b1c39d44038bce0e5420146d1a4460dac5b842e9863a0ba220fc5391b75079620f81e48c133bc41f78b9a87ff1b844da43c1890614bc368419b83160f0466d4005833600140a089d92766335c304854b053a4bdc00383ff1332271a503cf3b16cd131e2e984c693b3287430480050a960b548d692f700a20ffc50f837b1f79182650e819b000a0dec3048fc8932b15347a88cbe91f3474469684cc9117147450a48618cca222a287c66516650db6391917c85473cc46828214833700140cd8995086e0b544ec84cd224236fa100cec901ca38b20cdca07189e28749d0819a833b06742ea868a8337313c34d8a3710c2001c4ca8603000a0c9c50e8a0705aa066c87e8fbd11f24f9471b8d75247a0a8c100836d0a1d313e3e98b3f143a281c7de42a3854635d2614c6910d1e115c2d383c3079a1802396c6ef0dee1cb25f9cbf3099928e61e485fc90c3281c430499585be0012180c301216d0a8e1b682a290c328744ca419383b6218497181931472034a602ca030e81300e82082ae8eff09140ed83270efd0f0630783c097eb1ae45a74bf18e3a2fc2396c2c10e592fc629791c087930f242e884cc82070c2c08182e28c0b15ec3024497892e2902287c50f17e12fce24486fa97e3152c26583871b2244925f1c54b07fd2f6e28f89888797152c5b384cb079a1bbc11f428989120a22031c3cb00c50a2637782888f030134255477f8efe1e0410a4bcb9e7a3df40d48fbe97073ec47cf83f11c552c9e31e90e094732f2c00d4a3782820012517c5390a76296a514c577232128761bf8004942f485c10b4a0786f60012287c50f28520c52502c5132726001a396d32900351a7e28382af11090fbe1908ad6850b424439640a987f60fbc71d40058152155c5c1855702961a7c00280a91e960a12054c557029602a45028a1709be0a7434f800505a23d2c5039303143928162ab814b0d3e28145e681e7015200141688f4b145211b43e98c1f17c528a634f80a90fa6307c8084a058d3e02a43e98a05159d286634d8c1e942b11946ec469f8d3e282e2ab92448d3f0014011869e941314bc517469f800a155c0a58779146e02a45048a19142a119434f4a098aae052c0028779146e02a45aa869f8fa6155c00287790d3e02a460f82dd04e23ec24f9c54d25ad15ce27e8de088970cd419b89f2815315cc5058557170602a422587d30dae0a74a3f8a08889715cc2258557000a052c5b98a03099a19243e183cf014a0d02225c0a90ae6282c22586d70aae00145c1829d05a21de45e693df14521a6ca3f4a29905640c451c86b3147d112e2ab814b000a2dcc8c484cd09120f3c1e6844b0681282e2ab8005029600d4505463583be18d2505c5570296001451b85738aae052c2b98005050a155c0a58005006a1a7e0a5871f1e961a7c3bd4a099056271a2b9c7d317b615cc2ab814b01520a74002947f164e4044514930305a2282422f8a0a97db175c2e8840e83fb0ec42da81fc97b715cc01180048ae71f4c054947f143e3082054c55701522e0c2ab8573029518b6195806d1942322c44283030dd608fc0b986cb055115ce00280a90c5a00d4142c2d109060cac3e991890ae6175c37d918d050a49aa316c0a90c5a155c5c1c14b12ea120c8c490bf0fbe00dc2b9462d8aae49142ab814b015200142ab8b830ef221bc3a6848323124bd436b8bf109c618b25c1c0a90e3e1a7c5a1c55727392cd619d833516692c9e01a8004946f1f8406b8a37014a2dcc1a04a3799624e72509c5d30999250e238894293b7137c57d48ab89be29445bb8a98912f2a8c98187ab85a22a42054d45b0fa602a428d8add08da2d942b240a996ca15942b0846708da14ec44b8a4d000a02a43d5847108da22ac46e8ae48f57158c2b285390f56262478586c72162274e4ba82ae9313138c57240a9800a0c744c4847108da22ac56e80a9246a33f454a49898e4a00142ab85630a721eac489c35b19424e723d5cae70f562bf2455cae30f562be244bcadb15d21eae23689908c13137c4de41578c12055a3d0c51f15ad160e28d8ace82d30c8455340758dea42c2004c1bb042d00162ab814b00121e842ab814b001200143d5858300ea274c00381291066120c2ab87750e9a462436b81691312404203ac5830f5600240038129106600149b8848313a622aca18874d131201d22c1c009000a274c2c147978252259a2c1c7970f56002400381291066120c3a691890b061b5c0b447978252001c00484830a9649641e687970a96002492c83cd090646243d580050aae1dd448985570f561dd40048a13000a4dc44ed88970c1e138c6bd8a26912f120c8c493710dae225c12d868e94270024002858313a7191c297832f0e821b1435f823f079a15ca2c1c7ab0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67e017836f19d62a1c5858717039e0c64091833716e2411440c881b103a2bfc82581bf0fde1ee43c8854b19f21b5c3e991ad15c22bdc2708521072a0e3c35c84a10bbe17b41488a6f03e6099c0cf436f953a0dbc5434619827e2c8a1b7cc8722ae0dba2eec75d0aa241e48cb941908ae175c3ac45af8eba1a7c9db863f0e750dbe3ae813f06de2ac443782b314aa2b0c57b89a115fd0dbe09f815794aa073c18d875d1586333457f8b710a9a20640b580b3217241e46458da5003a506417c815685671d746458c8e821b141c3ae82b323061bcc086402f95da00bc569416f8192004a017c02f02de2c1c19d834916110ab6258932c82df2b4c017816f055a2c1c09f8a5506de091c6768ac326820da457f8501903210364828d3c86e728e4301436f867617948918367103e1e5482293c315fe3414570416f805e0dbc1b9874b049a04fc52a8ac326822bfc16e8ab10632152c197833b012e0d9440c8d19091205ba1b9c13f019a0b5c19d8a55150e1fb4679854b1032346426884c307490dbe01782ad960e04fc52a87511539087619781db20fe0d6438f80d50a0106e629787410372077e0ef91ec84372fe496c4089865e02220eec73108b106ce230934283331e0c380416ba09e0ab20aac24703b60d641978b7f01e2031c6b0907f12ba19ec0cc836e805f2b4c09f802f14aa2c1c58483391b6a16ba017c02f15a501e60ee9298805f055430c854b160e2c2c561807925122a74017816b15624e9c16e899514de17a40c18f991f0e10343a9416b95860da440d832f027e46c46c5828f063209dc3cf860f0e761aac4b1815f02d60964170416b9b1a508c10a402f80f24a24197854b005e15dc37883cd0eb60c1410e816b15620b7499283730bba4ea49ac860282d7152c1e6821d01be1e940d28259051e15dc57b93a926021ae47d18fad1fae38cc1ca9152805f2c1c561807906d2207c3f4813f14aa1aa45588b73005e4a2454e8ac3160e152c3ad830505ba4c9453785e9030606c40af816b2092264c7bf416ba5120cbc8f880f70e32465c10d8cb90cf500be9448a9d06d2207c3ca87e91032200c0f4892701be1b5c3758c0314de17a40c182bb040606cc0d880bd005e05aa601c32f04b24bac62546a98a961aa4318c63123591aa6561854b15ee1ae435487a5851e0b82354c96302be096433e86d70eb60c0c66187a50d5101e6583912300f22a1a3cfc54b11c6207c3ca93c315c20f0c9ac840f0b56300c3a94079827e29542a58b81103e1e549e18ae107864d6420785ab2726410415780788c331d14585415582aa1864569813f14aa2bfc5618ccd156221bc4d08af68c3305549a78b0a82ab2b4c0aa813f18a105ae08781150f061df43cf87d100de05ac30c93c298a3295457f8ac30a7e045c37182b905ca329a3f6ca5515fe2a1c56187ed170105563bc8ad305ae04fc52a8b0715fe29bc19c853f06d217a440c881d209e1e44099815518a2366457b4c51a0b602cc62841558e2212e4385415382a605540df4d998d7233ae1688ab098a31c640dc852f232e12aa5c9c6b5064233aa4b4c47f24fa48d23bfcd9924bd140e1ca8e9c8603150419c86e11a564a4405988cb11a208ec4038799030243fc15b42d98406206445c425183b60d2c12f83270e3a1dac5c98647128a094462885030efe0c049cc941312d20b62203c31b080d0e7619b8277073a2dc26ced3d125c1365e36b92568d171d7434548a1a4ba228475546a18e3a1a8487d499980aa03e22d4c32f0c9a16a43a049419fc6401c1f88e508fcf076c1a8894085671d742838c610aee0aca3eac319069a1c3433c829283731b140dc410d8dda056408689988d17141c96b82550fce13ec31f87d50d15365618d8b129b1f421c5624089842a02243a04d89819a0934976463b8c9a18ec0dc474b83b61d2a6c2caa5151e4ff45304d7f86320584a0582f5052d20ee307883a9afb10ac6fe4b2599ee4dfc5924d798d221a3432387749aef33dc5244d6fa6fe2a4a3f5c31d067630245cb90951036412c82a87eb187135a628d911c86d70dac471420d86362a020dec255019a115c346820d03793596852923493cf0c6c18c89e69abb01544a24d5b8b6216d47b3416f83b6412c67c86d7209e4cc405984d122ba12c433d91ed02de006a6aac46712d9093e12793ea9a7b413c9a28d349a6f26d40498a7a9a5b095466f4d298186031c00940c1812a0302693c53914b5348e18e8a589a3f2e0453c4d1d8eba27ca687c31b1485205e1a888169a171e5492e4d0788ca4d7a682c0cd268d337e06692c49853033434981bd03821a42349c0cd1851094619482510696076c62880b10c8e337ca0981c70d2533b60668b7e99bf191c9d74cdd96fe03c44a2481783b64b7a3fac62108ca205c3fa92a0902f14744238817255933563109230986b0f0c1a18c35026928fe1e18a3e93d3117c23389e8999f117c2338a26947f4104040438d88e20e341034a158a3a28524f8ca3f10e227c2663c093148533061e184d0997f3edc6948ec6997b32dc0bd4cbb883a47ea625c0550cf6086410b81df05c605d400d44d1a096152c6258cf90a1a134265cc07723f932d64d8809314ed283e50789c699472bbc2358ada964f1054593459d8a62167234fc75d0d3d14ce32185328a6b04a429a4c0b89a6302a1bec75d06f9) (ReplayFast.packedGroup 6 0x19245c38412831f09dc19e8c79100901be13b831f103601bc3ff9424830b14b437c410b850e0a6a037c7151032206c0df905503d500be3c48ad315620104584813f005e01bc12c824d160e2a1c48f8a9c80df042c0378247005e0c6458385e514a901be017810b160e2d6452a806f150d042e170802f0082025e3bd934e80df0c6438a83671036048c2de90551a5e1ffc3f78819209e0e145d1861f09ca29bc48e8d7f1d5604d40e88033019603f43db810a805f2ac409f8ad304ce29bc02082611742025c12a802f0e02206440d904f0fde01bc63d8bbf17d22d5c0b081cf0e1613ec2e6406f84c22a1c04b8b5920da1c5412a804104c22e84380881f0fd2206c3f788190ff200bc338842101be058403781cf279a2474043860f0c2a189443c8185031e46fc5a6418f824616f463c827b08f221344094185830a08a42df81b080df095454e404f835238647b781ab1e6900be0278759005d013e09f825504ce09a413086710eae01041f985df0d0e1a0c90882c10f3e0b8c5ac8ba106c6206c40f87ef0fd20b84155806f02c2000c70d81b10302013c1f083ed1eaa480c7a7406f977e203c5d8404f81be05847ba8e1b1eee3cdc23d804f0b92212c42787dd0f4e063c037802b27990fce12a826704d209843ab83f3008247443ba840f21661762171cba902c20b8a1f9c25504d209843ab87871a360fca171cba905c630b21f9c0410eea0fcc20885d887d702a41f5478780820984134826704aa1d5c3ba87a488f7010406f8161000611ec21587868f0b0bec3c247a59aea1e7e5ca8b6116f62e2c1748b68835b0cc418a41a98f3e06a40d68e228f3f3e540d38e648f1309a43ac47578eae0e043ab82690ff51e1e18f81610c5230ec5f48b71263a4f32054c787015225023c3c3e907ea0fdc71f4757812e00ba1f1ce5122a20f8c72243eb87d6393a2eccc53175a2f7c62182e9184501768e8805d08ad0b8e5ea8c3b039e3602160cbfd173a2fdc5e182e917dd025e07a809706aa0954130871f00820cc42a8855b0e32116416085151975025e13382e0812b027c86540018e3a091c5bf8e15018e0002020c0950bb2191c04b8145008107368d982e2837b2dcc9758054808302542ec8647039a02c44a280410379073656981cd15d91d5629786bf1931176604a816b028a00ba04bc0a3012d064605187c282d7028c65840978a621f0a04aca87027e05ac04a837915a617640b580971586064452a8a9d04aa0c0204bc2d1012d176604b832d02d6025447e8b0a804300842ec823a8d1709546d54095828a025204bc097150d1486322875d0a0e23f446f82f90eaa174434444a181864c22143c28724c9025e0a2809682af3e1c9688fda812f2ac409f8ad302ae025c5618a551b3a2c2a0c8c4a11585055e0ab809702d61d0c52a81911539055e04b816b15a646c40ab4097956204fc290816b012a19143458ad31616295454e8255063e1e1c04b881f05ae06043f48a6f0d1a05842ef81b08d171a2c54e4521827e1d5c9dd852116162b4c6c58a550a621c5c0e7831f06ce206440d904f209606fc3f785bd26624b0413d8279017e02f433486670c221c2a290c21f0a410256569809515d91d5e643816a807b4a04223803d0ead1486576852115a51e1e9708b0a8d3f0a6c34f416b828a05ac569475987021fea0b5c16b150d1d2e1d584448e770cb464a470ba816236c0f8470186c622e419d8bea8c7f18fc842429189b624c20b5c16b05211a7e223844907561064009416b82d61a7c2a08b0a8d3f1a7c19c835f005e33cc40c904f026a1aa605991b68d3f05ac19c8b0b15fe186667988192096497a2f2cb0b0a822c2c47d8a9c86c3138492b416b86be00bc313816a83c70d8432581e286c314c463686c703c505ae30c835f005e179434f816a83470cb42a685310e3a10541b081c3018a032414d80130f8611146708639008a0abc442875b0e5e068a1b0c54d00c905ae2a68339153a2b0c0e78361103208bc0b5469f8e8a186231fc1810361189e2a880cd00c918661af802f067217941b08819209e2bfc472905a82b318e432581588983073c5b8931d281506ce2308946818303040d941cd805e02542908ab10522191c130868f01a22bdc3ae8b0b05a22b0c3708cf9119621643c884c115fe191c13081cd0d56513438541cd81a22bdc64c84ff27262b84270870f0bda0b7453740898ffe1e1c0e680888c2f047c84a4521805e02541488a9d0c8e098434783190c8e09843ae8b0b208a22e457f8819103a412c3c88cf90dae50843e98af70d1a2b842ef838e849f0c0c0cfc30b0479025604a802f033e09541278521174a2e7430c861706022f0230bcd1d0eba2edc43789a117691486017819f012a0a4456185210636509a290d33f16150dbe60781171899008628389cf25ae13ec010424f849e2b0c6ce8290849f093c5858c7714a9093e147819185c209545618b0b04ee34743ae8507139e2bfc96b813709f602cc943824f05fa008204ac02f033e33ac1b7813f14aa2a1c6c585e50d162d6412a8541124e1c5c1a892e1194e025c40c881b0322413c8258c850fde29bc9988cf9039a058402986dd0db21e1c0f981f104f2189c30b808d012a1e221b7c68b1615067e54e802f033e2a1c561836f161612863708b711032412c67c8290833f067c148c13f14a9)) (q (ReplayFast.packedGroup 6 0x13a454d48138aae2f4c40988671c1a302c28e8bd1179e1edc1714813a09e412c6f38e21178a04345ec480f91fa0b8a405c13d15420acc50488970357146c54c413d835604f43d5c4d9153504f601a81ab148a2a84549813d18be431c54d81170f5504f609e8a9b10aa2a643f6d45b181504f654d82d1027a20648278de71521176601a90f889d32a644d08a9085d713a45c041ab806a29145508a090fda0bac0d5853b14122e9c2b088730f320da45ec930305a22f120d5c55705d628242e485d90a7606ac4398799027917662c18bd9068e1f1a175ca090fda2824175853b174e1584439879906d22a4a118c3bb2786183c0ef88a504621bc411b42eb8bb228241754805814603e23f6c4df15311f7618d90ea85d714ec27184df17a20bac5ee45d9953e068c1688a090a7600142ec89f513ca112c4fb831b1ad1176600284710aca21cc3cc8a93170217623e3c6a926411a9e18d851b0da904f65c08a76806b00d409e814115250a36353828c806b050401a813d154d1b1e55a8a791a9e2aca289c61f00b5124e3598aac806b04fc0a0813d0a2600d41689251092603b426c82dd04e22ae43638a64806b00d428947b78eba21ba249c557028200d42498a092739124e0028141006a1d143f080b3136e2b5453e8acf157211c40e784df0aca219c3fc82dd09262992387c6e30576202c3874513827e144a3d2c34515aa29f43ac8acc8b671b8c508420389b2080a289c13d028226dc56c85390a262b3428e84670f4a00142d98ad08f4b119c28e8a7d259a2b5c1688ab9083e136426f8ad10c2b282456745138aae144c002861515b22b4436f84d9235e2b5a289cad9136e155c53e851315ae14c41f987a50e75144e20a83450252147c19187b7159e4cf43c48ad10a26497c1d588c924b64f123d2c7a515a91ede29c88f28f4b183c4a145b389b216cc9bf451382ba4f0220bc513082d1e7e20a90e100ca225422a868c8f132814419413d827e04f23c3caaf09a62ab23acc5390cca18844624757814619245bc841283570d7c2ab81ab1a762a64171c32d05c51c0626c84e322d246f456f45c98a62194439d41c586364f3209ec13d038a2a3a171c6c910de4f4c3bc41c5827a26c409e81c50b92188c26c8701006a0b8a380c35f0aae185462f8e0d10ce412c4c58aa28c2b14c432888dd0e75172630a85c88bb328242ec8b988c2b0d7c01a8a9f08e2185437cce8b01d918565048a990bb3137c84345c986be29dc551831b06760d9c40c88212096211c92f911501da13ee5048a98838b04f40e242e3a10e2a7a0e2c1ab006a0d7c5a141ab95420b8c551413d827a06ac4d9413d838a06ac27d862309b204f455584671d1504f62a9855711ba2f346588ab325e6021c238813d25fd13ee1af8a7916e22064410904b108e172455685d901da13644c584fa8bb31c74094879710661f84555838b156d172626f911509f73f5455b8c77156507160d581c513650e1628f8ab4838b06ac0e286230a6e0cdc26c906f156907160d5835f173622e44108847038a15942368467156a2aa4555851f0d360e120e2c35f09b2138c07687d3155106ae0e281ab09f600142e4835f000a03b429b829d14d117261af85c889f70d7c30a826f09f61764168925105ba26d44d686c783063df2312c129098a42c22ecc3370bb113ee1af84fa8c2b0cdc01a835f09f617662ec8539138d176614e911d063626ba27dc4fb0b93136407644fb94121f4ca3f42038dbe11420e2c203035613ec2ab81c50b92188a0e2c55306be04a429886511e16105439d81df0d8e42c40e2899c89f7188c06888dd054218aa101c1ab040613ec2ec803500e6185426f8c208c2b2ba4541843515f11766150822909be176454693030bcb0b4453d45d9866e0c6c5b8911d104214e44238be115e508a61508ae915fa08a454144fb86be0b4450486c910de500c07684fb0b9301cc74544fb806a1a1434086fd227e119c5408af30da22af2101c1ab06be10541f9820309f6146c57c8a8308e22dc44108847247e3f54076939316c913ee0d583f306be09bc101871d065a17242ec908706be136427d45d995f2137c544835b0aa60cdc1af81290636073c5b8911d1032208427884f30a6e211c0df80ed0aca09d43f0846d062a28fc57145c986be155c3bc85c908e23ef22e4caf909be3f22101c35f0252155c364820310dd13ee076847b8d362d921f9c32d00464caa101c7c70ef106ae0d589c5066e080c3118537063a0a7422e4203938a0c7414e835f066e0d9c4b08d7b1032206c41086ab20aa211c58c87eb1c1a03b41f9871f06b600d43f082d10ab627b405986d705ba2f8c4ef820314190fce4ee89f109061f7c51941ab8356188c1f9833708f3147c29b831d08bb136488e43f387e613645888035210e2c321f9c36905832064825898a83570cdc77883671042211c160851f03560e16706891083570cdc16089610d56147c1af855705c606ac58c891315f906ae1af855709061f7c48981aa85c7147c3f542c1866e3bc41b38821108e206482582c11222262c26c8b111faa00d458642c18aa60d7c2ab82c112262c42160c3371de20d9c41088471032412c29c8c390dae46b40f3856308da1f4c572422988ce30c20f5caa111da2a8a0e8cef103ce44720d5cef11172206c3f78b11151a117457941a98146) (q (ReplayFast.packedGroup 6 0x204c03b81bd039a07443118261118a147415984e309be0ff43f58ae725ee2bf21fec98925ee2bea159c261118a0b4429d834319b21ef20e8c51d1de21b5427181d125ee29fc174898883a30d0c29d8b65122631920e6cb73065a07440e6862283a328240e8853b09be2d9461a85a506362a0a0e8c51d07f906f610c83911026007403b81bd03a21d346468813068614ec84a904f026a02cc97b82b31a2e312427186d48567120c2a691ad0dd618b20e8c1d10d9625f40d782b28d971d3464686d483a314ec646881318b61b2c49a81d08567137c4a141d18a76204c1a181d1122604d4059934716b906f65b9884b037a2824150820d05662d7436a494389c63102159c2b3068614ec61a904f0f9e20644678b7107122eca425c53b000a083462d89ba8d9728c44798a2a8c5b50640db86cb09550e4600e83911412523c10c8077159a18b497b86a989c62b2a316c53b0ac2219c97b8d1715962b6422f806d20210e4600e8813043201dc3168c01159a0e4431181a30e4a0d0c99080b304c2155c9a388c50d522b2a1c8c1a30a7615844349055072118b6600862c8d531dd422f8fbc8c5b2b5c0d182b315b2109e981832585a22ae210cc035102601dc00e884b064a0864a4a84270d521d4c3f5862d14b51aa600e8035149d109e1928219292a1aa421387eb14b624d613088c580da41e4645868f0dd604ea213c4270ea728dc5214427866e109a354d495066e0014876881b1042415442389a9084e28dc23388c50ac9109e58c8b44864b296410cca09050608620dec64704c202540de80792366004a10cc2b314120c941968b73084e07363238261037a02540e68218884f0acc6938a09126a0fce19b88a4864b24d419b800514b614e414188a4803b1aa4213807710261d4c1f98855064a0074498cb030fd62c12192c0ed16060c9419586491abe028c13080950f8646cc27e8102864b215451283430a76244c09a80b326661fac192491f8fd62eea3a9c6a915a10076650806d0aa2007444a875306aa2cd48e748df839e4aba354c42700ee204c46f83f316e6225c35483430a7607444898135016631fc5b241d1868614ec0e849139de20d0c99748df9026109c03b889707e60d0c46f854b0a76254c4898a190ac1244e433904f0b9a2b62482c07d0025237e159806d26661a6c059801d0f12254c60f9320884f00d4409842700ed236e3ab8622884f294c44b84269157147c52c442794962dcc3548427118a2dc440c904f1156268c30a8b648d53188c30a8756884f0fcc3548a4b066e43e446d88df0a72109c58c8b5a91bf0cdc0e848db80da4ccc83c8c8b0dd602bc07a868e918b137c59048a59a1e4472442c51b14a1215628f8b02909b2c1446b8a8490672be426e8ae28e77290c1038a588d53147c28d8b4e8bb311c434b41a389be2b3a03bc0771602204c426807715a20d0c29d81a30bb2462c1b3881b104241544238d0d22d22c0c57584e30a3e25aa2ecccc51605068e409884d00ee2b4429d81a30e02352c57541a395a20d0c29d855703462bd4437877914d21a9442a9333150a02cc9058b70834714eca2d883080ef204c42685d900ee068c354873b0a762c3418e88f30f57138c57c92f715c51cee1a1853b20de2c32354c6a906861cec26f84e30f564bdc4c48a1d15b51eae5748a1d15f51cee34d800710822d92354c53b0d521d3453446a98d520c4c0f346a98d52514a0d1cad505c6068a189c7890626210230ac3c318fe102406480c50f550b8e26f84e3159e08c697b8aca8347204c2ab877b06862b5c28f932101664d1c565846b202101de42685d9046201dc0d184df14122be20d1c53b034628241508a688347155c8db81a301660b8ca29850f8a362be203bc81300ee143c5048b6509be2824150834315d211949a48a2c8a1f282415083fd8a7629a203bc32d0e3a204c1a1853b0aae14c42a591b70346105441980b3019203143bc873b038604d414d80130e7a18e482787cf21a201dc40c88cf07460f345b88deb21662eba118cad5102621342ec850f102628242c183430a762b3456784651a1a137c5168dd910da02cc56c883f0f2a4d1c56585e727860e5431083fd046229f2287c50f09be1852287c55703460b8c56c85830a1d213601a8a53006a204c2ec884d1496221452b48978f120c4c5f14885866e22145278a1d14b1221619b8a590a3e171c6bd8b191486183c43cd44514a1213601a85d91096295c504884d0506213e1b48821108e15942328a4e909b155c29881a3082a1de439d863918c20f349c8484b806a292a419c1a30b91204e0318a8e90170c7428f84d30da91eae1d1801289f70ce488844e995464d0454841ab8a3e081c235924680c70b6c031413d89b22442031c035027a06ac522853b15260ce418e909511e6413c09a80b309d213642718a990bb20b4427d8b4b1536098499e82dd11f2018a27dc51f0a760c744798339153213eca248a7689d3331409e406380c626620d5ca9f006a04f4522853b0a3e06ac26c84e309be2a4c19c831d263604d448c80b309d20b4427dca971536120c9fa87df178e1aac4a544e997ce4d1c5ee41ab8a3e2894549413d85b604f455087ab09be13ea09ec13d006a202c5228aa10aae13a44098c5f05c606aa409c32d0f6e23f45d344e990260ce42748a9b04062a8a274c10d0f6e) (ReplayFast.packedGroup 6 0x1746147832d010a00d452143f3851e021401a832d06d60b4400e85370ac2219c8258b250ba2296a196c28f010a007426c83f30a3e0cb41478085003a12cc168810c865b0a3c042801d065a13641f9432d851e0dac16d94030c1e0b44364832d010a018c1a18123003a12cc27582a50bca073c5b8831b098220640df815f26ed17962138a7a87e70a3c16d82d1010a018c1a1801d0a6e15840fc8873022e1e642f28b7115710dae1478085006a007429b83f306d6139e5288a4312be29621f9c28f010a007429b84b3006a018c1b5808309ce22141f98a4a8b9721cc3cc858596e2292a273c28f010a007401a836b00c62944605886720964dfc4148a5a86d70a3c042801d06d6146c213899486d70a3c042801d096645a41b58063068614dc0fc8561022e21cc3cc84e716e20c92273c28f010a0074259916900c60d0c0fc81170bc907165b8931d03890dae0a2836a882f07e408b820315910dae147808500c6007416884b322d20dac273851b0b0a2afa1b5c34303f2356408b89b48183145420b4085810a030467785cb06be290c18d836b115629643f5896086d70b445048a4914a60cd41b584d90dc6296c1a687b705ba295c2f48a408b9702146778913028a292a1bbca5914ae353c4d5421194b226ac527892510b1043656384271605021616882dd122634b4168870106720844042837719e6206440d904f20aa2104086851f0b8e379c58043778e0208441bb408584220b740608913028a155c38e852f065a1b244379403010a1de21bbca7b0f962a12042c359095a12ac45985b10a0a14442e582a90eb64fdc165865706ee021443180c70b851c06168821112260514152cab9084e2b42108c2dd018214ec504870106721cd4108851f0b8e0a9469884e315c6315c9fa8aee854b21cc3cc82a484230ce42418cf3103a20843c888470fbe14643a6821109562c349fa85e90d562f6c38847df892214ec1fe85608e6b3bc44a38a8b0e6a2a2429d856309062464235883710364154a4986ab0fbe24d239ac97110e51c060608913028a28243d0848314fa2b5c19187011182211c56a81450f4214ec2b089190d521ef456647018e6a21c410386ab0fbe30ba213c4d910a5043656382071589030667780c114860434060895c87230d1c101410d8a760304541883110e61e644c5836914f9030667780c1110a04341418cef05b6292c4b781e3914a296a086ccef018222141c882db14960a0c6778a57114a296c086862b14a504360f1884e81830304213831b072204348b48d1d09be25f2086c0c1084e0c6c1c88701021a25f657e836b1329043668e810d12f91c0606086a7084f0e4416d8acf0b06109c68e810d15a2268455c40218eba00844e740c18182266438049a3960a4d1c57349998672196c57e8cf31032412c911899585a22afa380c70105b62b3a380c51b01820b6c213cad90346109a060c53b0722030419c865b15f233cc41088471a1a2ba40f182d10e0225f657a8853157d196e28d84df192503064c58acf12fa0e4426f8913028a2b540608ad113420c92060c145121214ec28d856110d2210c10f82d103c62ae4566833f264207e4059810f01824d1c56540c18c4203021c8ccef0722290c1c8897d03ce196c4ca89af151a05143f58a7c8cb72a2c1c8c97d19de26641c88a5913560514525865b1812296a452c539067622921c8c99912fa079c4d18391028a0c8c29d89a913bb23cc56749a986461b521c8c53b12fa0e424d1c9c5028a324c56b499999de0a0c4ca853b12fa079c1c889db028a0c8c0d188f30fd62bf24cac53b12fa196c1c8498b828a244a32dc1450cb5260e57c8d4f15f525f606f891292d7260c1b349618cb6296a4aec4df1505254e2b2856108e2143a4a3c51f1515251629d839092871acc55f4935a5ee2b6a492ccc7111e2c7a42cc46714291f2e6f387cb10b230aa48fcd8f1369244e16d8a0a90a70cfc08b858509ce07e2425c117194d175625891f90baa103a24bc4970539196e4b7865a909333dc4da480f86d22ae23dfc51b181611fc429419f8e3e0d6406a832b048e028c0cf8cdb06e9067e12380a3010a1b2c0cf801283c30cb41bc880e8187342c436409b8f7e2992042c1e10186106404d8084833f031c0cf48419606379c56347bd819a31fa3acc3e11ff908061008fb08ea713f4939422d9c6e08b47e744bd9e4212f47f9474b97e6132239dc85512622b42365c24703b60cac8b7465b8aae334a316c52d082a0324062829b0e96004a22dc71f0aa2116a2e8c76110dd169605189248953415463a44059486296c52b83450eb10e464e289bd12be26ba1c6c9c50bb22c3200ec2db00390ace52d89ab1486294429c846d06463594887421994ae0e344d541bd8e76295a03bc71f108100760de80ed003a01dc409803504320e44529851d0566101449882b304c20cdc036868f0c1e35ec58144058566147425484050c5912a61748b02880b14ec1598ef1066e01b4650907906aa45149fb865b0d1e1a2413385d106ce1bfc30088190d46413c09a80b32832115c20284a90b4a2a12316c91f1771169619b851d05d20c6c4248c6a8567147415980d10a7645a453442b3950a14ec19b851d063644741599168872306f456842b3804621ba10cc1bd003a2baa0e8c75314b1073656c8c7520aa27620dec2190722)))) (q (q (ReplayFast.packedGroup 6 0x1b5c63b84b7027e078404280ad0c120cc44cd80db006a00cc02b8a630fa6020496788c30f3220e42719139159502062ab8ccf0a1228c202bc35b0ab631dc02b83a702ba4994143828b228a1bfc8ba83c5184a267202bc35b0ab6036c06b8c770aaa1c7c0948057050e05fc0ae4057a28a11ec8ba801118dd00ce0f0813f0482059c4cd8c7701b600d425b8491025e1b4442e8a6309061f4c503808102ba03ec019874d09c62b2c8308d5715c900ce0568ea11df23c847c5803300ae046485187c0810302140f0813f0482059c4cd835b0ab631dc19880db096e00d4368885d0fa6298c304871f025200446c88315010215e48ba91e100060a542718abb1596238c40d9055259e2b9214acef9052a40320bfc55b0e3e004423d8b370de61bb425d84532082006c28683af095e16dc02341678aae09049ce86cf03c212dc20c813f015a287c042824119de09bc2aa871f025214bc3cb885d09b23a447e483a702ba4994143848724a212ac41785170d8a1cbc0bf8475083622047e08f3d1796059c7e143a7874e1f2c02381c708211b3e4cd8240883304fc2ab81e119de09bc20c86cf0f2e1c3c42e4419896e04fc056824119de09bc88f87e110ba14dc20c84d926f1106614e84188f970e9c256921b008d106620c89b68da314dc3a6856310d24154368945b13b11efe25c8f128e1f13647d844b782820784094878903c214b4120835b0aaa04a4042855719de14d422d8b35090e12dc198855b273a1c7c999847b22f21bcc05746cf8ef63ef225bc24103c23d2c29685350d9d11ee9fb8d912771106604289e70896444a160c52d0a2e10640c2424182820b0423d8241027e078409480ed0a9e120c26491ad0bae33bc97b82f1006a12dc59f874d0dae14e42b18c5d1f0221a41a29055259e2f5a25bc2c103c2090409f80ed0252120c2a784c9235a175c178874d25ee1b5c23d89b710561fac2718a2688f7050454682c102520784120813f01da120c2a784c9235a175c1788cef08f62c4455192cd15e50bc6241873117e10b06120813f03c204a43c4885c8483050409f82c104820bc404284b708ce2aac7778acc85e3271c2338af284830bc41608a81151a14740a0808514f2090453e42f182820bc2368c74d0a6e36bc57842f18582021417887cb1dde2b3428e84d90dbe05e421accef15250bc65558aa7122e2ada160c2c1151a021453c8eef0f7d0b060a086d1086a0b0438787df08da0784777812905e22b2a3efc4350da20b0423681e102522b9c178c553082a2cd422982f120f90b0604282c10f963bbc91f886720964cec6b747cb9d162b62160cab7154e0cec1608cf28e1f4cec01a46d1828212de042813f0c4911ee09f89c6886b050409f812f010a189421a84b708e211ec677923f220635ba23dc08508f60cec30c4435961e11c421a4625938e3c144d944b795663bbc56a447b9dde29e221ace8b21410a46371829084533c9c80784b71ff1089e3688a8483c3089c3878cef044e078409f8229137a2a0c01a945b15322dc440d90551e964b3c57d875d15f210d47ea847b15d108a611381e1027e21744de853728b613642b0895318ee079a113c227027e05040f0835b010a08a455381a30d72189456b8d2f0ab622f436b88ac8c4b068c4db8a7d0fc202cc2aa871f18ee2b5423892ff01262b3429884150c4a2252114c13f03c20d6c67780350452516c3ef87cb12ba31dc7ea8a888fbf156c36b83691036207482a87911a5e276c92b47cb99de00d409f81e1044e08a4a2d8c770e8a0da440d84df1a763f5448f84f109e62a7c13b833518f108a604290b104fa1b5c26f8978844f08a411387bf828229f23dbc8271515089e0a08cef006a0c7c114822703c204fc0768a9309a6302c0e7886910da1fbc82a87b11a5e2b5c35c87bf0726266c0598c7715aa11c40fb80eb159a021c29890d08e6b1ae4a1f4229827e0d7c3f680ec844f04fc1138141136d089e09f87ed137d07860f0813f010a2ab45418afd137a0c7c29c82270a9e05045678229067633cc40f87b119de2a6447d8af900ca1a6c0598add08da30c407588d503cd089e0f082270e1f0504567422783c22bd457e80851dde2ab20f0ccef006a0784387814106a6447c5498ad914fa02cc0e7831f034614e41a2851b0ac205e4433886910d61b5c3fc87ff0f22089c0c082cd05ae09d435c8711283a2992387c1e102822b6455c81a3163507866778035027e0d7c18c87010e6a0d4c0f080ed06ce206c40e87910e1e13c42798539151a2a8c63c82d711f209d416684df1b2d078628d81e08e6b33bc01a870f09e213cc29c8a8d15920e74551470f99de00d4380831906ce20844238d3a8e030cdc19d8aa28d932b6467b8ab88caf21d467b460d961a11c44e245e5822e1c3a188c3110c191746236845f13a116862388a49083e296a2c2c58525490fce316836b8256121c22d40c38c421194061855c865b292c52d88d714ad078629b8950810b17441478085006a078419688ab003a018c70688730f322dc4525828f010a0074031803503c20cb44558e0d10ce412c9bf886920aa296c9d981bc83c30fcc28e836b2806183c196828f010a007401a8557149e46f40f08a4d14ae11ac2f3923f0b0b168433f43f3851e021400e84d90ba20a3c1968085003a14dc01a80630ac221cc3cc83f30b09) (q (ReplayFast.packedGroup 6 0x14ec040802115122bbc175851d0ac612be22f8ae325ee127626c8b00840f026c040802109b2225c580409b82ce0204010809b040d0c564ad8d0c840f14ec0428207150229e414a8d0c840f14ec5c08821108e34340f9c4d915d64bdc5ae41b38366227204dc21f02ce02040108085013607cc53c88f71516189c3588a8c83e72e0440c881b209e412c82a8567040e189c5888d17187212e4581409b8102008438e809b040a06c626c8a8481371c740b380810042021418d8b811032207c827904b0fd2159c18a8627040a136458281f3187243ac36b8065232e115c28593f3195e2b7c69a9085049a2b0404d82b502c217ac0d8440589c62b9a18ac71d0c4e081455b8aaf097230e20f0c4d9155d059e04080210066059c52b81e104f302140198a47063205e45218a4f148a119420288f109e213cc29b839d041b294c5318a4883c300cc5218a4516e2206c82a81bd0e3a13645f18a5282cf00cc52b80810042059c0198a4f28b6343429b8a5302ff138c97b8a4c82cf0204010803302ce0cec0bf416780660214523831906ce206c82a81bd0e3a059a0bfc62714b5059e102919714a64fcc26b8a4c810302040bf82fd02ce078428e8aee82cf0ce429d8123010a059c275851d18be08345558a81039e2dc447d839d052a206c40e8af3157a15942a88791215e1b5c3ea417f8102008404282fd02fe14743a68aef15562a0414a8b810aca206440f8ca3209e412c3f4856725ee2bac08b8abd05ae026c0b0827915e615440eed1972746077213cd2c1187219dc36b863e83c3286c18a417f82ce0bf20bcc51d149d020601080850a5a02040bf8123067207840bc84eb153e2a2455981cf073a0c6c6798ac510361fbc385816105ae026a0bcc021010205fc0f0853b02f215820f0c33904f20c6414a83670aca2064235904b093a4ccc0f0449da5862a5497b82c39dde2a6a13cc53b010a29e4409831b11f64ccc55b41e38e3e2f8a0bfc033010200840bf84e514862914999832c82ff00cc0f1871f28b60b0c2b0853714a50206010808102ce05fc28f8b0d0e3a02145598627040a2c3c7778b0082ff05fc13c82950aca11ac53f92f70c4e114654284259dde2a3214ac31909f509e60bf82eb0aca11ac0f9862703c107ce19c8cf3103211ac8258c390dae01948db919708ae4fcc56f8ccd26da421455d41e193462b9c666839f113a2b240d9c409078e042a0bfc339010a347c40c88212096211c2b2846b15524bdc3138aaf24be2ada0bcca1b010a0bac5cf41678a761584439879914360a52040c021006602140408a47149a189c97b8a5b011b3bbc5294081806630842358a568043059c0408acf010202340d1853b0b06158443490550fde219c825904f024602140bf8aa714fa242456689d9063e008454981cf068607e409a8053017a177456c8717258205e4334866718f21b5c13d8279074a184456881f303e211fc21291a4804302040bf808d034614ec2c1856110d22b3482a89d910ce412c12a802115b20d1c22886d7074a497c568417f810202340d1853b0b0615844349055010a2a9c6978ad703662a4c1a1933302fe2b620d9c2550042078456c41a38066292a046c081159e02340b3c0810345023624e81670102160c01980851496048c29d856110d21fbc5538a7d15aa2b34549831f0c4211943fa81cf068607cc2af8a2d011a06cc0af816115964d1c5688e4f0222256224ec16701022b3c24e84dd09a612965658c7f15a112762c18ad51526218423dd33315b1059e0408167159e134c26e8acb268e2b420b3c081159e02042c1803302ce292c29d856110d61e440428aa7159a11ec6cb8f5688f7020456a84650aae1de480841678102059c5674293a09e412c120c58f2809059e0b3808109a6137456587bd15a1059e04085830066292c3138ad9068e1f1c0b340fb94fa090455340818526020407d82a108f625740428a1b14f111ee07d82a10cb62ba464984d915ea0bac29d856308be4d1c56e447589be1b5220cc1c50856130207dc08501f629e418c85991506146c0428a79209e4ccc50d8a8d09a617342a58a8481f70ce407d84190a3213ac28d81e708ea2064a1c447592360c6c19c853b0246413c8258567026a014c23a8a9916e2073c05e881b037e1fbc13d827926661c2c57e816502c61d243c586690cce15d223ac25500422bf477791b715e91066175853b0ac2196c08483390a76413c825856726662bf43a385cd0972152c57a43a782461c5c15881bf04f2047207dc339010a2ab4907904f266603ec55b84d30b9a152c557408185260204150831506320e9c5408b1315110e9e150831514360bac1d38af91066134c9a38b00874f0a8429d85631a1a304c9a38ca2862b02145598aab1b2a29e2040c293010246dc8b440818066020450d93330a362bf45418b811032412c61c86d7074a3bbc57a429380660a0c1498033149e294425285651816117c529934714990bf6019884f14ad0a4e01982932666036a149ca5109a613745268c7f14a506ce31087b9108606cc1ca84f509ee0a4c24e4295867202146798a7884cf02145234021a50e0bf401042419eca29920f0c34702ff160c8db816784062b4208cc03303c503ee0428aad0d4e29e206dc033110a078a040c085155a29e43538a4680af099c07c4033828209041ad81670ab6) (ReplayFast.packedGroup 6 0x264207fc539129d036e2c888e2810314dc22e4057904e302a01ec34706862f62012c62d073e121c85f4021804200cc87c40218066015c525853b010a2a9c53e831f004a00f4010808115ae23cc09b8ace81031d7485c82f906aa16bc152402180ae0094566851d0066292c29d802101662b641a380cd145a4cc499080ff08be1f3c5678acb119e134c1c48ad0807b015c0128acd15aa11940198a4b0a3a008405980cd13c62a4a012c03300ae292c29d8085154e0084059802501022b6401e87a115ae03345498343232a209201ec52100790206012803300ae292c0428aa7004202cc99887c920aa02043d0882515ad0206078822a804b00cc02b8a4b0a7629f401080b315aa009456c871f019a2a4c1a18135209e219c69d8acf0c5a2f8c14382a4804b02cc99887cd0ffa03340128a92807b19143ae850711fa0ef417c930101e200f202bc0330aae052c0408057004200cc5218179149e036c08580cd148a172c0e88e0d0eba294c85c82f90b5d042e02b8033149e05e40428a470042296c08c8283019a3bbc0e292f714a5036e01980570042295c17e80cd04f20a0a02bc03321f2020402b408d958e34bc55f40818a7600840598339026a413c40c80852872347a02bc021006602145218a4700ae02340198085148e290c06d8081148a2dc440d882120aa211c69d92cf14a2148452c40818066021412a80810216139a06dc033019a059c52880db09a61374529869b1499015e0198085148e290c0108057011b13c427985390a6e296c52980cd148a0e743a28a4880af00cc5218021011a516c0668a4516e2206c82a81bd0a6234ec02b408d94860cb40668a44810319143ae868e80af0fcc528404991921f2443482410ac10086019855702960084040804900ae023499985dd0a7604de0428aa714fa2b3456b896d10fe117c1188ad0814309dc09b40578092008402b80a101ff068c0198b3d15262b3456c83430a3a080c56892f71a2e1aa48d440a1811a020402b804900422b3456c851d068e1a2c22b91970bb6080c56881cd0e623692046c0330092292a02bc033004201240508a4b15262b641a1889715a2080c26c84770776115a024c0ff011a05940248081004202140d985dd0aa218248cb941908b210740e9805714f234e454540578a3a021417490eb156a10640b0855900ae29ca0e9ca7718ae2a820d9c085155617740a7cd3915e103fe0468165009202040198a4f148a17740e8408d82ca012401081b3011a074c01992f71b060f54595808503f603fc2288a7881ff1474091831b039e2dc487586d51032208420c904f2096211c0a78567026a014c05e82050e2e30e496081bf0b8a12e433380ff0d32184455742059c1a268a0fdc1dd1545074e97b80851556074c579408da5ee00cc0428a5b011a291a0d9c165009200840d981fb0a3a08341138319040a2dc487586d51032136422f84051a2e2b7a102c227063214741028a7e844f14740428aa914f2117c3ee420d8a3a204c54a8319040b117c87541fb810a2a0454b8aab15e62dc440c904b18721b5ca1081d39dde2baa0d9c165006601240d981c582f229345218a4514b6117c2e581fa836700cc527416580920204010825502ca0d6498491972832156407c41658102095402480210aae059407c92f72746465ca0c8559001e007c25085970606337c2fc93e10d1a1dd437e872f18c506c63a68af10fd62bca0b2c08104aa012401085570d16115c8cb94190bb622bc6d2841d0e6215643ba80570d2501269998048821722ac5238a590d6a21fc4a5820c80930084024919727e501260408021014206c444b853b024600cc595808503660774102873b0fee2a145578921044e08ac97081cf1582021c0858819194e4fbc0e981c500920e9c334866704f6059449e87c0840b0214102842514f108165b8881920964dfa0eec2c3102506ce44b8085151a2a8c55b8b05036626341158ac9010e071416b816114e906ce5738b051622135c66241b1814200840b3c0331486291452d8b711032412c44b8c390dbe294a050c0810042019434591b70a0a115c9f988ae8103020456a80210102059c05081b1036614ec0428aa714fa2b343108d0d0f4621b456b85510f2a4f0c0ee8aca83672a4c3d28ad8836306cc04091b7036106ce0508167010200840428aa714fa2b54549847b1bd609fc4678ab9108e15942358acb073e06ca050c0810042028435484d925ee2b420d8c4d915a102860428081154e29f456a81670a760284566851d1a1a219c40181b1018629941268d8904763d5c55c81810dae0cfc13b82b68363020456a81670a7602845668a7d15b21474061930314ca03ee16b8ab88143189c0428081154e29f418f8ad515b202842898ad6814300840408ad50e3a03ec2358acb0142227207dc081004202142b288672096081407d8ad105ae1b220b3c0810345028605087af27e5026e3019028810300840408167013606c454f8a8916e20c6c40c82c1161e0bac577851d095e43aa175c07709390b0682785672096345c61c84b9160106c604d8167010206c40104295825a0b020f9c037095506c629d808503e629e453b8319052a23ec6868a8d150201dc0d841f38a762e0441088471a1a07cc5c088190a76136499982eb236e2132175caa31a2e2a6a103cd171031026e103809b02ce))) (q (ReplayFast.packedGroup 6 0x23c0d9803f00662964029837704221c7c29b8be302f9023e0198a57004220a40198021007e06cc4d58085148e1c7404783d50922296c29c811d02c6294c0b388c9119a1fbc3d8879500622f8c5274167a4460b4c52441638a7226ac23884d9247e219c8258d6b148a092c7d8411d807e00cc0d989ab08e20214523880d1eba2902079c16114b6294c36f84d90c5e3daa047c08f036600cc5268a5909c60862047c08f018720a4010408f804200cc52b82df006606cc0298021007e00cc04283290a5e180c95180c301e6291c0478a4081872cb458b80b78bd2023a04dcd1b1a664ac48c09400811f05848498f72807f023c01f8a82811f00fc047809b0a76021453c87b71a75026e04d80210366023c01f84df016a146c4d78d5914ed026e047803f01362a244ae80210a76146c2b0886b0f221ae44b282df14b9026e01f808514f1023e0198a43007f00fc0108033010a2944047809b016e4ecc0f38aad15fa2bec5c9882509522bd205bd3b306f20a8457e8ae9068e119c7c086e105aa2afa04dc033007e2944047853b1306021401f80210e3a0ca404d876115f202dc28c82a111a642b4980859d106902de0108033007e294404785d9280e2a6204dc033004200fc528808f15fa026c28c850f054211c49c0892315322bd420a854b038602dc63f80d307464d6205bc47112462bd429d8add16ca254c433886d2096134441f922307762afc0e282d314d5026e57e8af908e20efc7c8886710da1b8436f883f157e2bd41698cc109a229ac56e8b650481023e01f81b3137900fe047803f01360c7c06180b70d7a021432e802100660a0c81887650f1e296a061c03f011e026c042865d0042137c0b1409b8066021404d8323148e02de29d88f28137021455a408f836600fc047853b01360c7c042865d0a360084479860d161a0e344ed856315421ae4435879112ca29cc1258fc4813702140de408f807e06cc0198a5905060862029ca2f06ed00fe01f81b3011e026c26f802106f202b43b5851b1ab202d454b8cb500a502d63b582531f91023e0d9803f00420de4056876b006602dc44784df1d61014e2338ea6807f026c010803f0a3600cc0298a570a76137c69d8d5910ce2a7c0479407161d023e8258e2119822c02029c0850066008404d80c30a3611c40b3853b0bb2158c433886910d61fbc3dc879109be1ae4082896500a6068ca0382df14bd014e825904f024611c418f8717068e3e44599841f280a4cc471081530db21b7432f8053016a04743e08783127a023c0fa41a380420b7c53a41678136021401980210186146c0b38a451052376c52d4167a80e146c23884df0d72296c29c92a50b4221ac3c8896505a62902061cab30a36291c26f80c305be2982061c4710a76158c43687950652030c92e8aab0c1e0dfc39f409b836602dc010803f105214ec69d88672096026c4e38e21137d02de0d980331355026e4338cc1138d01a64d6944103a5019e28d85371122320a01fcb65006600fc03392bd149a14ec4798ae480cf019c042803f0cba06cc010846d00d2026c29d80b71a92058e35c81630eca40c20b1c2d502cd02de042895f1569026e010803314b24ecc15940698a3611b40d98033010a01a429d86c71a921574586886b0bce089a034c21914b1019e01f81b3006625144d5403f8366008401f89b900ce0de405683790ed62b6c0498eb080cf00cc4dc80210a36293457181fb00ce501c573406788e2107c16a8aba807f00840d9803300ce1dac1bc80ad041a026c12693b308da146c29d855d10d21ee4433904b209e21b409181b300420214118831f04f212cc0d18717068e4cc4a0285bd016a02dc082841f023a1f043c18163020e0e5c034803e83472bcc35c8093034509e60568eb101261e6c7108af2849b223c2818a4e84632adc98182d51549026e01093b3013508361bc876b1ab60ec204dc0850042271c13e866f05aa26d2033c021041a20a428d846d0366008401980850462048c29d855d10ce21a4436904f0f72093418f809b096609e438b8347266250142de80b5016e09ec082841f023a2b143e082d30f0629c40b1810700ce0e5c01fc08f007d09ee236851b0a761574433904b258233e42e2904f266202dc38b831f10d2048c1a385bd280a12cc32f851b0aba21a43dc8105083e1b642f3811d0b0a1f0430d893c84f311b428d8278813711b428d853b0aba219c825827b19f238845808811036a179c169809a84f711b428d853b04f315744358791161e1ae49ae424d88da14ec2ae886d107e219c8258ab71566107c7108aa5155e0b4c2688a6104830eec0e24231948e11b428d8a5b14ae14e42f3855d10d6089e3c8838e841b00840d98033010a0834499851b19ae158443587911366270c2f3838e841b26fc41489ab0a360e444e34205952a2cfc34b41fb8bb22a5208ccab513662aa447f8a47156e11b408c41d382c23db20e8d0a11aee294a0e6cd371579071603585eb080106f636389b28367051401041ab95f6134c581416796222bec4708ac6826f29c453981ab14cd03be233856510da1e54434884301261884683843325fe1ed42f193c302cd00c623380930c42341c09b80ef01d607d4025803083470e5421841058d721204082849e82cf02dc01841658d7233fa09bc465090a343208cc53b1a9e1a5c395410b88be) (q (ReplayFast.packedGroup 6 0x14e46a5401d80c6007455980d5003a018c0418b0d0a3e00843f59289161d020e559802102d62bbc04180d5816e109c1688ac481070084123813701aa00045878ac526822c0416e8b73141234a457c8ac526822c04206886702164d1c571401d80c614ec04181b11a1a219c434904f20aa33a455a81a9003a0b4442041a98a763434434905519d2219c28e846500424a240108247209e51b40598b11266a34d40d488408363020c03183390a7600840d88ab51556147c18e931b026a02cc0de881311e235ec662846b0c1e2aa4a2293470f0d06f647681bc8363020c031855703ea204c05b801d03621dec0fd851f269e04320fdc02105a204340fd846b199507ee19c81fb263635ec6628de70c1e134c55e9445157d07ee5788ae5158e028c44e8117035607e20d8c1f5016e008419c81fb036251143078d7b0ea22c420fdc1e703f60dc40d5886083f72c444058afc83eb00849448021048e06c40e9c0a30373033407c41b38c760cbc0dc408380c606cc04141bda5122ada0d9c53b1a95020e010816b1556020c05b842705a22af2041c021048e03540008af3157a4d0457582dd0a020da2031c13f14ae291c0d980b700c6007429b8337037a22ac52c831d123249ec478911d149e1aac23580831b9229320dec1b3016e14dc010816b1a96293a0d9c0210366296418e81bd149e246429c81c5a512296a0dec19f11da296a0d9c02103b6091c2d180d50002293c0bc8a5b1492119462e86e9019a294c11d81a985ba0ab20d1c32f12ca497435c860f03722b3a06ac71f048e0d6409b80d5043a34a4307824f0316419a0bfc17f0505061614a8184832714b434f405389c2014a019d1d7006500c62a9803082fb0cf446f416783524c3a0b1c353197904f6296836a807b0ce401e4137813e1b2a00ec4b3003904761bc8250823304ac3f3410190262f0a05bc28f00390266080828c80c70a3c0314079813201e205ac33d0fe5023e1218192810b00ac1104069843e313a029c461080500fe162872c80670c2c1654031825221ea010c031006601a40d9803f148614ec04780211516021453c89af08ce158c91c8868807f00c40348a80804300c4010803f00d2023c01988290366290c546834700a602d44f489eb08da2eaa05ad2f704062a12029c031004200fc41480690066290c29d8a8d011e158c4338d1700a5023e28e8a8080d300c401f8033010a290c53c853b00d2251c545887f259e2a1446088470ac2138c97b8a7e80d300c4010803f0066290c38e8379151206cc4d7847110522f8c029ca8d12462a12018c06900a6008401f8085006206cc05a808f2766147c392853b016e35545798aab172620942548910816f147c39289c713662e4c05b408f807e01a405a83230a3e1e34460884703661c94706808e816b06cc018803f00a6008405a80ad02321d3457889c513fe024c2338aa1023a2c443b289f3027a3ac208ec53b0ac6219c68b8db7122104660348031004200fc297876b259218cc194873d0d8a1afc00d85f10815030e57987d7154502d6018803f00a600841bc889705aa0432018c0530a7600c40d98119018604640d9803100a614ec0428d71016a26ca08cc069007e00c4392808520fa340c6e440c3938635545774031804200fc01880c30366183403492f71222136467a901081e71e9c1cd4031807e01a4029802100622c440a2860d124602de97b8910806301a41ea8053007e124404281b3016e00c407989c300e64bdc4918b0081e7021401f84910042014c03483d5036602dc01880f308e24bdc4918aaf15d61e6c31082df114229b2079c085007e1244029806907aa06cc05b8031053a26ec2328db725ee26fa018c53b138e2adc5878af31a1a21a443687ef0f621e5401840b78366008401f806900a602141cf92f7113a41f4043860f0c7202dc1a380f31602080c26c847707761022079c52f01e611c449580b3232e4e8c01384a681e70d1c14e8203137d02de4e38ab7161e2c1423888a109b2351453a8fb104962a8a05ac7a3137501a60d980530a7600fc04280690e4a02d44dc8aa91aaa2b6c43f808e816b01a428f8725016e06cc029853b004200fc0198085016a21a482a88252766046205ac5630ac211b422f84d7011e26ea034c0b70366014c010806913722b943b58379015a2b6c28e8093040a094c74c406980420b7c04281b300d22ad44e2898914e611b42b2816110da1fa495c4069816e06cc034846d007e14bc01083290ed61cf4355805309c6159405a886710d6413c3c88b7728f6297a034c0210ed6021419489b309c601a2077c9a7000502de01082df0366014c29d80b701de2b8c6a789b8816f008401f808501de2aa45338ae315ca0ca42978603254602da077c1b300a614ec010803f006602140778603101a138c0798497135a04dc538856108e20ca429785e710da1e5433f860f06fe42b2079c1610bda0dfc7b940ef8366001c029853b004200fc2488085156606f44d9846b088603bc2b28aab10ce412c4148be3156e388455740538042014c9d9802105be021401f811d101a058c010803314824bdc07941638066099a08ec05300424ecc0198a4d010a00cc0d98a4709c604740108053036600cc3b58379015a2c54758411d9156296441288c1007e00cc45588471a4e158c2b085d109ae023e44b891080a7) (ReplayFast.packedGroup 6 0x409f802300424a241be805d00ce0ce429d80b1156a0c6423a8081223a0ff45814067948a296419b8067148e11e405b4067a872418c967405d8002008c010837d2512098409b808300ce017416e83390a761d3405f8d391552110c555932108be02cc0348457197e065459b405d80ce0ce43a6805d01aa01b405b8dcb09b2364a06ac3390a761d3405f8d390886331205fc98921562ad2041c021004600041be81370e9a4a2409f8261149a293c22f80828163079c2d2874c80cf204c69c8aa08047051409f802100462cf456c8a4b068e01dc101806715a2330417191a880ef147406a87a080cf008c0a286a9159604fc5258ad9068e2cf4000802104c2155c10193210ac22b4405988671a2e35e48db8acf1eb62b341ca845f1f3d008e000802104c2019c01185190a3a147c0998077026a19240c84077867214ec010831928723bbca3488190166201405f402380ce0ce429d807707aa000401080b102162adc01186c116220c74837946909b202cc4d1410b80020084101810b05ba02dc40b8d2c821714ec55792f719822ab44338d3a8163019c19c853b00ee00040a2802104c2155c18c808128d244740599347126245a43aa8d79274617ca033c077027e00040108a5b016214e419d820300ce294c18c92f70506447203bc13f0002008408580770a3a147c0998111026a04de32494450ead04d628e874d193a0a82099caf302d62c42088c339287220640108eef017e1924a2288da817f0a8468b86a480ef0084000813f0216098403b80bf043e076c96f83511a5a069416e8ab70602361205fc021000204fc0858077067202fc2028ab7016e0b4420b40bf8672080c05b844328b6338a03bc3390a760c64a1c80bf223a206403b84048217293452d84e30676302452c816b02f2293c101930308be29247a68cdd016e291a058c10b02f1019e52d8a470676080c3f582dd016e294c52c8067016228245b9920112163572085c5a5110902fea1c8821108e0c647068b8d223902f626c8ca105ba01b41aa8a650d222ae42ef85e48107291452c83371aae3ef40368a4680ef345c5b240678c92104c0b380a30b7100060a2800080c701e40b7401d89164bd2000c021003a2b5409f8a4b0a76000404180670f422b5c1f787a3159a018c568807713b9018e051805700c62b3c2b0883b2889019e0418001003a04fc525853b15aa0084197928915260d0c0b58acd0a3a11946868a2d10da21ac05987950f22019c56882e3268e2b2c2f393c30c1e1c44044c6ab0d721d042978ace80cf0d0c29d802102d62b346868867209e04cc435879110da1e5428e8465145a02fc05e890901be12cc08884d9054a06cc0d18acf14ca019c12c8107033238aa041c001003a04fc525853b15aa008456c80890f422b5c3d18acd0146020c5498deb10c23764467806308d61f3c6a984a48107020c010408995b200840448a93111603560b58acc8113008456c853b048e076c2d18acd0a3a11946868f9110ce4cd43708ab88003007409f8a4b0a762b540108aa7000202245668d0d10ce413c94480b7012f379c1924089954e0084051819f102602dc1a1816b0f42018c0fc81170649018e26b84d315962274567400180420074553813f149614ec56a8ad9068e00043d08097048e02245668d0d10ce412c99a806281130074553813f14962b641a380010f42022404bcad9154e080c05b4083848e06e2000c01d15b204fc525853b15aa00842ab85c9159a222c6868a9310ce091c000904b00c71b2456882dd0819007600e8063027e295c0418d3916190226010824703a5020e031813f14ae007401080830a3a05ac5774083867214ec18c808108ea44743d58b0080c7007418c855700c614ec19c80830a3e02240f3874d01aa2a8447d83671622206403b904f012e210206ac1a900420074031808301121d34051824719b6079c28f85570eee22743c48ae5026e42f442a4089803a018c041851d09d60ce429d81230632008404480d502160a8462f83671032207c0d994570f2a2af413b884b037e1a9411189011269042e0b5802081ab147429d816b01a90226010851d09d6146419c853b02460c6412381db0b460a840858af302aa2af4a1c82771096206c35280890a9a46b4326882c8217008412381db0b460a8428e853b063233b455e884b06d2081c35240838a760c64041817f021604d44788465029d04d655087a3152d042e04183390a760c6401080a3021611ac1b386d51032413c09a80b31a722b9444e9347035505fe041817f03534a24010417f867214ec18c817f03d623ec4788367162204dc40d927b20aa1af457e8a1d0f1a2bca0bfc021048e042c23280cd01f2028c57888ed15e504de2358ae711da2b92085c31921d5020e19c853b06320084041928902d6042c47884651946020423a8aeb25ee2ba2085c315152d020e010853b0632020c0b58b1301ab2a5c47d8af28107008418c824703b6168c6768b130a760c645798abd10960da479c8aeb1032158c6608ca280c7018c041813f1155020e0318021027e05ac0bc4063803a018c0108083027e291452c8337143a35ec93d8a4f0c1e1af443c4083803a018c18c808308ca04fc52283370b3602044108a53108e05fc2b24083804205ac09f8a4e80c7008409f806314b223b40e24063838a076c12385a3149e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a40198afd1622015c042406980d2023c06180851dde14e407f80d110cd03fe6058acf137a0de44a940d1804600840ed84b30066412c364834b048a321408240c3804601a407f80d0811f042c04780c300d200840a885370ac221cc3cc8023006604341ab8c0d14b504360199087161d030e086808502a200cc29b80c30ac2219c435904f0f22379c56c80330e6a05045a8410d80d2008c0198ad901ff0ca401081db1e16194412282d7282502fe18c80fe80d30a8403485390ac221cc3cc92e1010a0a8403485390ac2219c8258cf701e62ae4011802103b60a8429c856110ce0d2c1228c85209602fc019810582820742079c2d501a3282c01140698542021429b856110e61e6403483690221030e0198ac880d300cc85d82a1010a14dc2b08867209e00cc6f382d51591019e20a82c88093191c64c81db04924ff4a094023810a01240a080690966008c03340858002042a034c03300462a8a01ad17920fa0eac0614023810a01a4024803501be0084311887f01be00843118049004600d477780d10042012401180f311ba2b5a079c02101d61e846ed8c3e81d700cc2ab88f481a3037c01086230046012401a8eef01be00843118023068a2b3428e82028187001c0184069809200d400080210c460a3c0aa40238092050400080210c4614dc0118049006a01a428f803302220cdc0618c47132e11b4307806d000200843118057021901a60118033004201a4588835f009200cc2ab8bcd11ba1de2011c049006a000402d80210c4601a418c802281870004047408582820122034c0490282044202dc0330a3a2bca024c00100b60124522405b8042188c024810500b6021406188ab183a03440348a4681870d141014085868a2214101405b826601260a780f3020a19c40108623010a030c40980eb068e2a8428f83210092016c82a838b18b22a5c3c68a9481870214010862301e604145bb87cf119e38845bb904f10ce316401080330186192403641658c9241f2042c0210c46053c042881310fe27ea024c53b0091016e19087170a76048c433886920960a4c0a990550e921d1c02d87290dce1b9430386bb0add053e0798105029e042c0b28c1d00410596259806701d5053e01080f3020a188c60e80d1029e059405d93a482cb188c60e80d102ab00cc312414f8a7600cc047811118b60c6455b411180662b62079c11101e6053c08540f381e604440f38d590042136431140f393620444047802103ce03cc3114111820a155c088837902950546019851b15f9044615080210c4604441c880c38066030a088c9b10042188c15080f3011d0416088810514ad044608581510222041452284711bd623ac46741518066041452d41338066296a088c9ab020b044454f810b026604142388922829f204c5508057153104ce0758111820a2ddc3e788cf022200849bf8622822304440198b0e822304145bb904f10ce11c491f810a821b00cc57e4105810a26c2079c343040503ae0198aa2811f00cc4e34085853a0d0c05f89bf0066080c4e34033806633bc0884033800200cc01a810c810302cc760403380020214088808f01e60084075808f010a14bc474808100e600cc05f86f88103023c0428033017e03b4075831902220a7404081b319de112a075c0850222023c07580f38f660082075c08f010a14bc07588e9004103ae01980850222023c0828ad5006602fc0768b55086a00cc010832f0a5e03ac0d98ab881d748fc43687950bc221ac3c887b110ce200c26c86e30522243438686ab01d64ad43a040eb84ee0cf433082b702a208944ab899f01e603aa082c033136d0216000810b0222023c63b84d90a6e0214605895313790216a2d8111011e021401989b708e231dc56a4085821604440478c77011e00cc91f89b7004221b43d88111010a4a1465840858066136491f8869136e21ac3c8886d0f621ee42c18acf15aa242456686b902ca04144b2899b016632044cf808b01090446000810d806643e205fc0050041023e047803300020084002887f01d9023e01080330002001407684d9011e02fc14e81e70e9a421c5868e8b0c9211b483e8ae4817f00cc000800501da18ac047cad70067000405f8cef017e00840028245064e3d5c0478dbf033600cc1ba408f83b60914193834f0e3e154421b8f5701b236fc4ba808f129a09947ac864f22cd02fe41480be8217188c01040d5882a2cd417b8b26817f050401080bf01aa204c000800510fe244206ac0bf0042035400080051222042c43f82db148d042e28f84d91ab1035605f802100020014488887f05b626ca05fcaa1000200840028911276602fc06a847114b20e345bb8d450e9a079c8278087113a219c62c8ae481ab00044e240bfa7662c3205ec077036902de124908e8163192c31c82ae81071a2c0668c9e80ef1b7c3718ac880db41f457340699dde292a033c1dd1525017600e861480470cdc040400180420004130813f028a008c02e8a4b25120df4549806700d22a9c05e80b680d32b5c525853b07de21fc4798ad125ee2b3a033d28915260d0c03b8261159604dc3548acd2642117c059806908ae2d4c65f405d804604fc010800104c24a241be806706720174650806d118a0d543478cf102190176010802300020df4944813f00ba019c041831d067214ec69c88f3155a4bdc0f0906e8107) (q (ReplayFast.packedGroup 6 0x8c68e8804101ea0194a0c855121a21ddc2ff8224844f443400942259aea05fa111c0a30c92111a000c00123fd0886000836e805f000401740418002010210ec00117f1086e00089ee843300048914211800228f2038c00100e1083600087fa80170004005420780022d62102c0011b15080e0008c1a83f700045de41f9800246c20fac00122ad07ae00089f883cf000459441e380022c220f0c001158507760008c1083a7000460341d1800230620e6c00115fd07160008c36837b00045a041b9800229520dac001168d06ce0008b3a836300045ce41ab80022fda0d4c0011645068e0008bb0833f00045d4419b80022e520ccc001150d065e0008ad2832b0004493419380022bda0c8c0011381063e0008b8e82ff00045374179800227820b7c001170905ae0008be482cf00045ea416580022c1a0aac00116ad05460008c68829f000463d4135800228ea088c001178101de0008ac3026a2b040888ab9063a01dc619893f14922a44002815080ef044455c813515822b2403b9046826b00045618155000204d4561854518fa00045648ac302ca2a440a78001158641440a8416580022b24561833b063a15146778a4902ca4cc405991971a3242520b2c7c90f9e41544678c8919f2344c55f413589fe04d49c98aba826b00040888ab91586149c4a18abf026a1e44270816515921d8c83c86d70e1905960008ac30a4e2afc0adc33b20e9042e000815b02162ae20adc00109062b0c2a1857f0286014c5248ac706720c741a48367157a206468c81e3159105560a48ab882a3051c4da41358222207440741118002042e0a48ac280a70004561875f0eda2b2455c813502a2044452489b500022b0c2a085430a5615b40d7876915762b14237945701664cb46a88459232e0f3455e85151a320bc441e8abf00a60e5427080e1021505460008143158504d60008ac3026a053e0a18a48826b00045608ac91586052455c813390ea3882088c001028e2b0a086c6431259042e7f092051d41041639087230035040606f81cc81ff000458540f380022a72063c001153a2b0c5858b0911622ac2060c00100b62b4a04dc00115c102060008aec80b7000407f8081028e03cc09f8001008203ac04d800123622c2456186b500b5026e000804101d6026c0008b0914aa2bdc19c906c813703ac0608001050e00bc02081e91612295435a833928762c1c16b8a6f02c249ec6908db50c1e026c0c9868d1e8a031c4bb8196818300040208101018200046c58b0914aa2b0c54e87150dc6045c0c74101800247fc0008b0920da2bda060c00106aa47fc6c581e900820cc40008041063607a45848a9d0e2a1ad417481cf16e22bb469088191036183c0df87ef0ffe09d406090ef05ae021c0ad8a6e81e7051c040813f000203cc7778b0a81e700045ac861917fd020600080ff0002036c0408147161102060798147027e00040178a8714aa14fc5af8c0d1b6a2064051904f010203e207fc14715fd03ce0008147156103ae0008ab081b700040a3804081a3034459786b31661034635a8bf4818700045d48c3b185a4b345ea40a98152030c73283f51ca9030e1fd83f7202902a672f902707f24032014c3eb015200a44a083ed1fd100a61fc8028817f02fc5c886b516d502fe35986b916d902e60008bef187630b459d8c07187a149491d408f8002086a046c00102022f945e48be90a4a0e0a044c31901b5021600085ce80e70cd402d406f92e61cd2036c5450a2d01a629f81230e2a148c4b4405b86420d8c93d84ed00dd015e19d925e80930c8429286291a4a0bd41424033800202e2011c6df0b6500860008c16800b14fc62d4001804633bc002800105b643e2002c00100ae008c0108085000a00cc55b8049023a05041c28391148d01260028033156e015c0428aa7067601241c28202809300cc0028ab7154e0cec04280210046136410185190a3604d464c8aad00921aac3378aa480af015c002806913662acc238856510ce412c0028033156e0214710805a80d3015c0028aa71366421c559405b8282291a002c00500af136404240058002015c00280f3010a14dc011802103b601a4036834b048a016c28f856110ce412c6428cf70282292202dc021004609141a580850282016a036c069010a14dc019806d0a3e023c2b0406d95ae195c5634069810a14dc0198ac91622147c2b0886710e6413c3cc8de70fc9016e01181db138a296464288670716159462c8af10c1a0594572400580ae016c0348089004200140118245183a076c042834b06be0504036808d10ce159462c807308e22b8c328907c811b008c019904b190a0742044c05b00d200841978085011a191c77780890cde2ae2046c08d010a008401980eb00e61594047c86710e6412c3cc92e10d9102360428539053a1584433904b10910126197852f009101a616a806880db0a741c889aa80d3008419780570a5e008c0348049809203aa034c069010a016c777808500462b341c58867209633bc7108a4a80d3016c29c829d136e0c644a7405b80ae00cc4e3808500b6219c4398069209e412c3cc8ac906d2379c85d86c880b7021429b80210066158462c805b0ca201b2034d45b00660b5456c405780d2079c02b85390ac221a482a88672096023c911808c811f015c03481e7017e023c16a8ace811f1e3c16a8ad680af) (ReplayFast.packedGroup 6 0x1224261878501560eb43a986d3015e030c03f40ab9ae60ec405585b50e821dd20aec04502821e5c3ba8224811f153c26586ef05ae480c1e68cef11f20b4400e8045011e16d40bf804f01d61ae40c940ab9aea1a241088178811f0504677813f020a0ec400d818312ea1dd4135808e803b06640ae848b003a2d9c1e6816312f602ac0b541998a9e447c7b1830305f20c249a3819920ba0edc0dd8137055202a62d5821d0152026a0ccd1ad17c618141da416b92f6499430283b6804b009404040c38c9611ca02ec0330c12030c0fa83671032412c01281ab03ba068c0b5805d0e2e1d1c279839c831f04fc0c841838252105429884c5116905ce674808082e3059c1ef8e5a82db000c4d292bf1c3d059e0ab815b07ea0f74724415b87f20fdc3ac415787c645441fd83e51fe9055629585a882a307e40b383430365053e81e90370cf2407a09ec4ad26d243cc208413b828e000209bd27f076641746724111828e270a081c33b25a903c60219118819347bc0648fa907f63eaa064c3e507ce3efa004cd730011031e0638a4302860662063c19901e2031c546871f0ece1d8c3af813714fa2a245458339069241d41b38a81150620648278be3150a1f6c82d40c7833203242a08347018e29ec066c6e12811031e08889af019a2a240788347033216ec1b480b31032207c82587e3107e33e492f82d71502031c5428a5d08d229fc2f48102819b04ec54180f1033203343b48a7d02b62a2a09dc8f70332052453e813d02762a2c0a78613150104ee0cc814914fa04ec54293411dde29ec1688a78829f06640a4873314f904f60cc814914fa04444d780f1270241445448769151504ee24181990a8603c43b68a0914fa224c53c413783321d9c3af8ef114f9040e2688d1707762a0c27092ba81e306640818a89019a29f419c80f111060662078ca8b069203c2088c1470331040e0cc810312fe06642a180cd14fa0ce4541856d0a5641d4545410383322a140818147135d040e29f80cd14fa0ce40818a8d10ea497a081c0cd14fa066449f857114ed03c66a68a80819b05240cc40c9829229f2063c6d70dbe4ffc40840c181e60e04129820c817314a40ec8d46813f14a48bc4095941e2bca046ca810c3e2bc2041ca8919aa2bba03cc0590fb20c3c17f818b0c1e08540f740638256142c288812d0026017c264405d82a20444966814e80ab076c1a88249047900960f1819901e60ba40cb402180660642000c14500ba0084130802501820b4409f804105ba05fc02a806300f249b4000808300ee0742041c1cd03ea0cac371808302aa079c0da8db5030608240ab8f851a823dec93d860f0e9e2fb421586ab0e2619ac7424083822e078c07982bb063a4c3445c406382ce06cc0e981c5022e1b8c15d88090f9e379a02ac06301e20084130802501820b7400084572832465c58e910d03fa01541e880a312921802031c02100f2154402e8261004a030416e82d124da0cac00080f923660234031910d0a1a020c229408d865609840b8809504260c1485c86811e7d020e22a83d30bae156c18282a3014501e60108261004a030416880410eea01e202ec02104c2009402081db2512033434592df010605143ba845706a24f841e385d48043009400a805d004a010416e82d105b61dec0bf808d045a0e647ed90790041023616d82d105ba017401280410ef649b4944807980421bf47ed405d81ea00bc168824704b249b409f804104ba1dec012800100f2017404680b902e603dc04f40b9a74617f204fc32b2711023602e840f08220f1c12b9201044901763018071203240a47958e6907ee08840de402580820514012825904c203d49a3877b0136180c038901920520fdc7344025828a0324012805d27160f341e1868d038e16b4300405da71618dc321854b079a0f0c09d84890996075c08140258192051409f80010082009402e860f0c861a040c5938b0fa630a41e682630c0204ec16e8b7d05ae070424480b9011a372c4178519018d017610b80f1013e4cb41e7805d00a900969ba868d004a068405140258c6e190c2a58079004a46cc9658013008e35cc8d68103855e35e2064c0c90fa6026c081807901f24cb404f83cd079e004c02e81a10052169c2fd41038082000406487d3028a152c0788217004a28a49658063008e16c46b98a170ca646b492c82f90b0e1eec3bd90b90df60b1c16b823a81930324081801d00c64d1a081c0011e62026c01481c70c0503260b6804526b2180c051c029013501fe10e80710ef640e202ec48b2596040c17d8214804b0bec9c74001804a00040cd8145018204dc020877b0626023a012c00100ba00560a280c08003028c16e8001002a111c111864f08224da42fe401580f2028c0cd80f9000200940a280c9019a0cac66d813f00820e8c1d085c3002601fc20a82d1221a13f424687c30c7a00541e2899d06b901fe15486cd091a4432000c13f0146066c07c80cd028a065c00082dd008204dc03f813d008a0eac168818f0c0649b479f413d828a01e405180f90192033466d85c3002604f410b933d24fd04f609f81bb288a0a1c09e835d002901fe03c80a3033603e40648415088a13f403f82268337066c07a8456841300044cb419b814608c410487c301ea50620c7c19b20ea063a118c25d048e098412c80a3046108ee02087770449))) (q (ReplayFast.packedGroup 6 0x41041e7936503ca0372049c68d0126270a088c11102c9024e8b0809322c219dc33c8fd082c73b2c71780e51f6500a6014841100e90586230807480430104010408f811e14ac010415f8d661ad45fd4023804626fa0aec641015e0414a1540a9881e02a403a411f81d6047c0cb40d9882a15147ab830d08b20364673415b890622220a7c3391a4104de20a871d1e16194419787c322f2029487d81368283053c81c8141207d053e0a787030e1240ca0a7d03b0e0a40a20a0c707206104a627e8c448207150c680409b924a26aa04cc099035901d604d807515ca04a404d8149159621d404d8143149a15040a48acb02064a4437082d11575040e04d814915962aa40a18a4d00ea2b940818abb1b3a04a63c98ae68207026c03a8ae502064a345734103813605245658143149a2aa418c85411dde040c2dd8c6715bd01d603a8acb0292026a03ac141029e2b9c094833506722aec03a8a4c8253056c0948a9482b7053c573809b028224fc571834920ea2b6c44b8adc825305040ae89b90e4a41a404d833721da41d440d8add20aa04a45268c5b09ca26143558dcc8253050419b907515ba120c04d85270252053c573809b1866116c571834915b5053e04d815b02ba26e4828890f01362e5c30988190fc62b6a0a0cadf02822b9c36f904682832b7c04d814f15c605040ad415d828e026a0a7c14f02b7050c526414f927e2a543b18343029e2b7c9d98acb0f2615fc572907515b9053e2598548828314fc19c831d0692414c3ed8ada823b0dfc08e413981a6263a09ac52f0325047609a800b026a04749d980fe823b1d0c16a8141023904d60a28190823b00cc0dc81e101fe03ac09a82031b3a09dc67c8d2b032e232c05d880701e6030415b834b102a060418f908f018d03863b4866280ff0c74191819e807f078c0708165007e04e403f8647029e1dac12f811d033a07840bf90f501e5055e0758319032d053e01f80e100660b8203fc03301be055c0bf815b029e02b403f80c71ada48440bb8e9282b7031c019815700fe037c056876b065251040bf8d6d01d5055e1bd8033018e0124040414f835601240d8413982ca03840f1803f00660de4170413583c21b8407f403f807e038406f82df029501fe06f807e807f038406f816503c6050400e80ed18ee00cc01f80eb023f3bbc07f40e181c2078a074c87519f10386020819080ff009403f81a28193092486040ab803a052a054c15702ce056c0b88e4681471ae457d40939f9619d47e6408f8a560102036c529082a01b2024c0eb009205fc0b0808f27ae02a40f1408f832e05fc0b0831f0fe21fbc04788011036064c04980ab052d024e0bf8161084207a406f80ad0126028a024c19702fe058418f804903c602a43f887ef1002206c064408f8fde206c3f88801032e05fc0b0831f011e032614c80ab85da33ca047c0df084207a4056809301be05fc0b081e90d6a078c297880d1cf639fc139808f10ee3a0a054c0df032e05fc0b0831f084207a405680931d5607c4307821905de0bd4a1c881b0ffe0a5c62a80a3032614bc4068e7b011e39fa051c49b093239fc4598e9a811f1aac38487390d0e3a0203fc1910126020202ec5d325d1011e7ad8b38808b0ec46b986da8063149c8e040258126031a00ec143003a00c40128cef223e3d8c199803f01d603cc07f81e10632185a01fc141032d00760a08197027202cc0a0813f0062009400e8cef02520644075870101e603fc10892e10632206440d881f023e1ffc3d881e102c60b5c0bf88f9008a021c023803f101a120c0ba83ca807f057c0438319032641d435c81e3045602040498299018e09d41978175007e0b32022c0e900d64d6404d4031827e0082012c13f0042007401280a3006207242ef802521621b5c0a0819713361d1400e813f19de07d40c880b301362e0c02280e7281d01161b4881f0f6203a407583f706320d32018c74502820b82012d359003b04fc0a180210fa600c400e899b028633bc0a090b10de21bac09f8191008a0eac3cb83af010a08fc0124045803a050c0a0819721621b5c1b4881d0f2203ac0c98361013500c600e835b02861d140bd8b7325960bec018905d076e04dc054403193360d6c0a1814119de05ec5b982e10e3e1e5c018939d076a14cc012401d828604fc0c8854f028233bc00e87d3008a447c9c583cd1ec60be40218129042200cc170807f235a0eac17886d70eea39c412d805c80ff084403f8775043a19747728e6f01c23aea03fc22b1ae60ec42da8605180901162a7814119de04fc022938b089e0074021807f235a0eac3cb86d703221dd4108805d00664f9412d82e080ff0504677813f27160f3404785790b6216d43028a0300fe1dd43a08237062e065c07f80f306d220640f0811f01d501fe2d885ab0d1201fa047c14119de04fc9c583cd003a010c08283b1011e280c8c48449091218f4057826f04221de410d8fda811f04fc67781410a9e04a42618183057a1dd403f86890d1e0724901407f84221eec0f589c3026a19940a74045803a011409f8cef0282153c16b82d111f201fc5b39259099a13f424486f7015635cc1d885b5011e1d04197826b1eb63cfc064816e8157010c1d686d3011e030c11587790e71023e3ba821d200a026a03fccef05ae23e4168801d0086011409f8141079a480c0ae808f09fa) (q (ReplayFast.packedGroup 6 0x20e6e0819b1ba102063598b4880e739740d88ffe8057051c015406f9e1a38440d38f1080b7028c55a4049a03640d40cc902a80834c444b5403f838a07047f540358106031c310808c8067393c6be8e5c805b40a40cd9010804f009c7ad8020804f149c055402180423fb480881c51cc100860108fe70382390a010c17500ea396200acf171e26066478a400b81963e847d881c51c59000600580150002031a005c00b023a064401980210372007408f81cc80430474853400b805a002c01082d703c1002e005802702ca04740cb8191006603ac0bf8369103a1e4440f87951036415400a80c7010205cc234832f24ba05f430786ab0d7204d43a0400b8322009c0058165023a065c0bf8369103a1e4400a80c70ef60bcc0be4027823a065c0c8803301d600840f08015018e16340798337004e1d740f181510c6a24540c8803301d604740cb858d01e60cdc013875d03c641b40c98d570a32348430783a902a1009e010934f03c100860c8803301d604740cb802101e6009c0e68ccd0365009e01080f306b204740cb8191006603ac1b4881d0f2200540638f570dae046c0c080b7211e05946698243006a05fc0c986b9249d008608e803f004e05fc010814a807f064405980bb133606e2013c1a5023a065c0c8803301d60da440f87951032413c13b83350556055c00a80c7032a009c0dc8ccd0ae2048c09881cd09ca075408a810f16be00fc0f1803503261ae40448963020e1df43e8912d0b3e1f4c02540358aa218c2013c551023a065c0c8803301d60cd41558015018e0074013867104b600fc8368d2102a2064c307879e804f04740cb8191006603ac1b4801d039a20743c8881f0f2a1ec440d881910061fe413b833505560054063816500164d343bd86e324e201bc08981930f66020401384691902178c048847d011602d4357885e804304740cb81910066055c3d482d8802b0054075802105a2078200ac073051e00840f0811d032e0c6c01a80f3192207342c681b9002a064416b9353009202cc9998080806b04740cb833700e600840f0831b0082064401a81b9000a1d140e6403580420784039811d032e0cdc0e7803502ca0c6c2aa8365103620743c8928b0e8a42c43ae81cd0dae078c67d891d02a21ad40c9860f0e1a41f40de4041851e04740cb804100b6078c53181711aad01ce08e8197051e01cc02d804103c603fc19d831b06ca101c40d808120aa34bc44b819280e704740cb80ff1dde073400e802c806b04743388073032200d41084073823a065c020813f03c64aac0dc4035823a065c338802103c20c6c0c88085005a266c1b4881b103a1fbc3c8807301e6073c0fb8081003a42c40e686d702b233ec01a819280e71634016c11d029500561478014804301cc08e81e30082052c67782ab00e600fc338811d03c601040c88211032e00840758369103209dc19a831b03d203cc13781cf024606e492880fd244204940938d3f05c2344419a8369103209dc64b88030ff2206c15a899b016619f4664934d0d6e1abc01680b481fb04740cb80eb06d2206c13b83350556065438d8d4303120b8464d8d15056a19f466486b912ae00b407e90d68247048c62d84f1037d01ce08e8197031e06e4039819100560cd418d81e911c641d440c881b0326413c82a8de710e207340d48080831f063c039c03301d604740cb86b500e506ce67781b883530c4c0ae878882fb17a445d415d96ea472a0a9c0b326a505466da8d56829b16fc2c9866d21be075a0a2c229097a12e425a8f1e82770f340ae40f79d4237ec0ce8ea281eb12e471a40df85ae180a065c0cb038205d471340cb9c5601d47cf40c1818238ac0da8fa6818306b40e08e2880ff150c87440278aaa0d6c297875b27ee12ac2aa835b0eb61aac013870d272e05340de407b853e06da025c1c7009500be310802e80e30a24061402f82c2012a015c04103c600bc0b2825501e600bc0b282690056065c19b9074805f01c40a2821f0ce200bc16e816e80e304fc01585230276030403881e7027e06a4020861f036619c44cb8cd3040d01c609d802b0a4601c419c85c7018d01c60608196805700ac16e802e809705ec33f402b832604fc09d802b04d200bc0258255010201ec03880c680f70b440a840718082078c43888c30f3233cc0cb404b80560954134802f02760b44338803f01e601fc0cb88b910321fe4063817f03c206e40e782b102fa239407f402b805e010409d80df027e07bc060877b02fe0b4407b80f5005607c4301807103ea4062015c205032e07ec32c8ef106d207e46f98eb71dc63c1c735902d203a3cb440c8153005601ec02581c101961e7444341f59cd207140d88fef200622cc2588d7483e30e7c09e41ef843e05140b741eb82c207960bd900683bb0cbc33d8db083b30f0c2ca41d787aa17ba03ac3f100e901ae035807483a7118c03a41d189c201d20e3c46f00e907161f6807483830fdc03a41bd89b601d20dac3e500e906c61f08074835b0f7403a41ab87b601d20d1c3d900e9067e1eb8074833b0fec03a419b87f201d20ccc3f500e9060e2f6807482f7179c03a40358a5a00d206ac55101a90026902800880b70d7c02d417985164f2a086c25b0219023e0478c6c82ef0414105417587d201d20b9c17303c505c6291819282df09b409d827082d7002c0c841678a96) (ReplayFast.packedGroup 6 0x40c72e81991ca5040e0cd819d201103760a4806d00860edc2bd85771272123a06dc0db202e067472b40db8332070473340b78ba6052c20a89932406063a033c067016e39340d68e58816f07040da8ffa80cf404473081b1200101760958487087d00ee7f5808b2011003e0078103015202446b9868100fa28a4397803a801f0114457800f0e5e019c0818107000e020c0148f311ae606842518889105e1a1407c8e0703963cfc4d6400f8222036c34280ff00ce041c0148f311ae6410c0d084ab02be003c0069197115e0f4c02e80b7023a037205bc93b05f202da06dc067020e00a47988d73208612ac0af800d19ce22bc1e980db054e002c40881e902da000c05181bd201a3c847c5820f1c9d028e051900e80cf174c340807c8067019c21680330151019e088809101523cc488c800f001a043c005868700cd043e4dd8ea1000640247d88ed503da1a1c0638603023a090c06e40339e6200cc0878ea1000640240f680c7042e1a1c2e0410f80e606c42158e9e81230244087809102a238f40cf8e4682a302440d881c51fbd0386188801a808f011c0af848316ce05ac01b813101c2050c8d685d7231a0b448b9403789064bd4241819302be04d409d8b6701060db401b942080a326dc4e28051137904ee0a1807d01e6131a058c0eb139502660e881ea80a30ce483a40478906064a022c7d3008a00240238083015200a40708143013204d4a10848302be01443c085d70d860b9c87d40998052020c05481431ae63d7c21c813a808f01140a186810d0605ac0a880470041011604c8195024a044404c80070286011406f811b023a00a4041843908820af403f84890162030c31e80010ee502c61e680a881334dd40cb8143008a037c08d81250c1e169c1b981c9020a0b5c16e818b07862d9c266874b01621d3c4e982af0c160262022c15b028603f408d87370e5e057c3e98044832f0f249fd404581fa0114014819580fa03cc509415b828628a43e9807d010600a46b9813502b5009e01582728003009c000409f813e00020aac1550001064e8a7800080ff01fc00041918f5a000206cc0d90001063e82b800081c30384000403180620002036c06d000102e605c8000831324a400041838afa00020c0c8ef000105fe21e800082fb0c3400041759ac600020b9c93f000105c6655800082d715fc000416792fe00020b2c7e3000105863c9800082bf373400041599aa200020abcd870001054666880008297353400041499a8e00020a3c8650001050e2a18000827f151400041358a4e0002098c763000104b62a3800082531d7c00041278ede0002092c149000104760a18000823715b400041078ad60002081c569000103f6295800081bf14a400040db81b628a2068c1a500f503060e09024817f38c47da81c11f81028e7938f0301fa4082005c0b5001626ea049c4cf00010226869800080fb180c04485fa80f700a44598f3e80cf030471681b11f51013e453800d2231013676680e51f71009e6a3845b082a434c497885b2266036403d8902803b0074013874502921dca024c2d50ee5009e00481d90ee20076088800902d604a497a400b82c202d44e14009809a00040a481110a9600246a6856d020614ac1688027023645cc0dd82d7058e04746ba80be801301f402680010292044400e854b0ad6001c00486ad09961bd400580830052019c41785170376010c4738d7307620b4416b8495009e0124051816f1c0e024a024c7690091013e02789ad00e301ac0388ed5033a4052038c1c101ca3b7a035ce5f1cca066472a4049805206ec05f80d1140201ac0b680e3030637fa005c0010012001c2b5807d001a013408880df0d0e01e4033804700150026088801d0a1a122400480df0d0e1a049c58da502ce0f3400d85ab00150026244850d000215ac03e800d001e01340a48111003a02a401482d1079a130c0dd804305ae417c3a28da501ba00243b981dd00e21cdc1398449012602d48af400980521da4024824923560022024c351016600a40dd8511000e0cc411a82cd061608e434280d1009e290453285bb0092048c5b140d181a22dbc08385bb1c2e07440af8c728247048c0f68eb31d721c1c75640718376077402280710e8101f603e83cf2715047e0ce81991c5504567178fb303823efa03ec115000204a4026807d01be2604089407d809a045424580130002047c497807d1aa1048e7b7800303323da208fc04d076600a208ac387023e0454096812b0025047e000854b009a05240888d4d0ada0ecc08d411da07240c40cc90228237009c01441158002152c26586ad070e15ac00384c5083a32dc00941138d0e002a026c00105a2508437b85271f1a120c2a58dcd229e013435082d723b6020a088c147000101c68738070821f07040d681751c71041e05f80ff8ed2000207ec039000503ce30180892119020e04180f31b8a067465240f3838206646564083810632a2047c0c3011d03ae19a9074819713e40448602816b071c0e98aee8157241c57d40a38ee6181421e835120f502460488fe11c7606d47ee4091812201d40d58ff2812339140d18e4e8113072404485ab0bee032c7d84089811217d42fb809115de074c08840918b4e16ac2fa8089013e0592045c175038a3972044c0010bee05840e38147137616ac2d3809e810b066c01f8f5b2049)))) (q (q (ReplayFast.packedGroup 6 0x22a03cc03b0222270c03c8665136101e608889fd0a7a1d24468879900df04443e2406782220474022881102b202cc9a9904513ad01060978040809304d402440618ce60532006c3a3001900662618018805700ec015401d8076007202fc03b21e5017606f845a80b300ec2fe402d825600b2013c03b004d014601d813c801f051c16e8a6500762b54234861d0e4a49742f488991136413c08884690c3a1084190831d154e003c04b8910801f1f4c3388021032a05ec0079012809307cc0c9400b82f6044401d800b200e06f40238048802304441ff89c6801b004400683ab1d19013e806819d1ca901360218904805b1c84246806c8043019c010804d005a013c80c81c11cd1013e0ce81991cb100b60338021009a00b4730404d809a050c0b5811b01be3d6a026c14b009d012609280ec8067003c019403f971201fc73980e51c0500ae1c08026803f0c74563401582fa005402f8158802b069409f817d0192052c20a80df002a0f141d083a30076007c015838102de09cc01f85870b1605dc8938d09027100fe00d863d26c9007e06481a502fa480c00a83a1078a0124026806d007e123400d801f01a218f40ef403f82fa03240d29203002a007c1d18013007e027403d403f809a03240a5817d034a480c00a83c5009201b41cf83c30746004c95b801f06fe00fc40880d119620d0479f91b905a2014402c895501ce38b407a8e0e80b33ec43df8fba80a30144042403f818a00fa02ac091022900560a58007034a05f406480df007604442ff808300da339c02a87c319c201141e988110b02056448183ab0f5e47c402c801501b501660488fbe80ab04fc06481a502fa00ec2ff8007003e010c02a8f3f010206ec04e805d00250156064804302fa052c00381a5007617fc041806d19ce0444092801f215209cc70b816d013a0664009806f1ace204200fc13f01be06940be80610182013400f811a809b04ac02c829b00f1007e0be85db01920124088801e809304141d08006803f03240d280c102fa474425885db082a01b403e83a10746007c02a848d0b2d007e0d2817d23a201844468f5709620afc1a8801f03b607fc024401f834a05f403e83c3102247442ed80b700c203241d1839f00da037c09f80dd111a3d5c25880c1082a0b44024801f091e034c8938625009a08043848162803f037c00f8179014e030c3e1407d834a05f4258800900f9037609f80df06fe046a064c1a502fa02dc01440c182fa474409f8936815f0a7c6134091823e38b40cd8fb0802b12e400a4077825201da00ccce700324ada03ec8af02f901be70b806f0972399c7cb81a71ee101de079907880d3174c03e405b80b61ad42494055815e038201dc11d00aa05840348a59007601a402a812d026205d40b08afb13420624563406980aa01dc034803b025a04c40ba8125159e26840c48ab880d300ec03b8055025a04c40ba817302e2024418e8005063a2a5c54c847f09aa01a42c48423202101de02a812d026205d40b9811d14a2051c64488c30f3243b45224055823a049403b8a4b024a01dc56c80c1159a01540c88ad680ab0d1c01d86df024a02443bf8d2b2682031c05980bb1572015454940c180ee0474092803b027e292c56c86df045e34aa03bc191007601dc43a805680ef2144060803b012214fc588800528ae329c55180b3022e04fc032807715e60d4444f80c9018d030601d811d1a46411452d403b807602fe09280b1822203b2048c11103222714045831d208a024409889c68123024404580b1138e14fc76080b3025a3bac08d40b1823a26aa048c11d01160c7482788190122275c0b988b9139102468278819106e022e09289b6810345944594075812203c405440178222005c1e988a70aee28d4014403b82861f4c045803b01be001c02380750102010c21d809d013726040e180a9079e004a040c03b008a052203ac08b0076037c02287c302860444463403b81161f4c023803b0262047408883b302e60a7c0ab403b8fa6022c02383b1240a239c7ad80090c0a0504093803b03fa0434170403b8fa6002404580470762181408e81110076026c04587d3008e239c7ad8141024e03fc90280090162044408e80f7010a29440e980808077022c3e9804711ce3d6c00483b10c0a050407f8d7300760ecc9028f31022204bc05f868d074a02cc14f8233043e030406380750245030604a9395020101d603a87050e063aa205fc9bb018e18a44e240b19c023ab40ce8eb281171f4c01081070fa6024c0898028810b29444ea80b1139901360268e3280ff2e2407180e71c1101d67438e031d6a39dc2268eae80e7037432a403f805603e201dc03b007e06c40da9008807700ec01f8ff7038201ca01fc03b1c96394c0d68072807700fc1c9808b007601d4729403f8242040c03f8085007e037c20a8149013e010c06089812382043a01fc103007e02166f18da10b56098a01fc07f010a00fc7f2408580fe040c09080bf01de00c47ad90130382021205fc07f020602fc077c04f018102fe20d844f09fe01fc08183cd017e03060609012817f04fc08d8f310b5644647ad81b700860f040af869d030e42243438217018e51bc0e080ee80ff040c7208e630b5601fc1d883b5026a003445381430f76046c34380be80ff16ac6598121082a052402183b700fe043e22a81588207) (q (ReplayFast.packedGroup 6 0x2b5c30e90090b4e0202009c0b328ad001609280b102f6033c0de900700d205f409280b1037a005c80880870065000e00180ad000a2a5c00981af008e035c04c8a98802702b40928a930e8602c477784e905a22a3a002c0ad024a2a4c0b28108800704940028ad9007a2a8c00f80fd0026008c05280b10d36035c0bd80cf000637140684023882a04bc82788191702027c65880c6802704bc092800515462b640118013016214fc0624023800a049401e8aa3025e007c048817b0046029405880d701c6038405d806312cd008e092938d15b1007e56c80430046052c5794005824a04bc0028a93003e02c405287cd0f2a00bc0bd80cf037a401c33f8069007605f456b861d159900be0928005152604bc00f80b1014a1f2482a816115ae00bc566800d26ae2a9a017c12502c22b5c54980a50f92415400a8a65005e2b3c03e907d113a01340698074805f26846978ab9059e2a9a00fc01f0786011c22b80bb0d36309a00fc12502c22b5c0bd8001159a00340b4809c800b04940978005003e0da440c881f209e1e546f380b102c200bc0188001006e120c06d800a80732bec1a48ae8806f035c01481fd240a239c070805b00e100060928897000100c609783c3008e115c05d937526b2309c2d589d31b3500be092812f005e0f0c9ba9359008e011422b85ab017202ec1dc402f818e00bc0258003011900160b0800506320c741688ab4800b04943a280b1067200145508349152e005416b8a5e803f0494548801f000a22e4058881b02c2042c82a8ac7246a2afa00fc161003d0066092805d003202c429f8031018a0152018c125003202c402e8031026600da018c18300623d5c36b8125003202c402e833911b220dc0338819209e416c059801da32e115c38c80488033006400e80730012324401c401d8032049402e8339003a00dc01fc54101990076092805d0672060c0189075008e019a00cc12500ba0ce402a8091003201cc9ca945706d200dc272881b02c241540188c8924f6019c355815e8033002400e8019007306bc01b4007873e4fcc25685730d56183c89a40038296001c20a801501be011c00080d70086020c0048045005202a40368149017206ec1e684c509121a540478003019e00fc032806b0d722b3c0378d9d0111000e00180a300721c0c02740399df63c8c80a8039200d00fe0e0807903363b72015c0b10dbe4e9405980b7007e00ac16b86fc80eb025c204841501be04bc04f82d7014d005e05a80bf037a3a8400b807481c702d476b40e181760ecc06b802881ab033c0f2407d81aa0e7c03e40dd80d205f2057c31d015d01de38f871d0085003e0a284cd01610036007800c807700ec03b4069807601a206dc03b0275036601d921481af00ec0ca407180e2003205ac03b016a0032025c04b0019034e088815c819700ec09f80ca81a304fc09b409582220252067c1c70019032601d80f2804b00940064035807600d205cc11101710016002800c818b15c400640c3827e0612060c03b145100fe01f800c8177044414f40b7930e0032057c8a3001902b69c0800c814f04fc8e640a5a51e003204fc111027e288a04ec89b0019026e01d87ba812f00ec8b6409181760032045c4690019022601d8c70810b044405640818076194a03fc03b0cb101ee09f904080f30394006407380762b12037c03b1829019e01d8af880cb00ec559405d80762b5202ac03b153d013601d811104dd010e01d8772806f00ec587403180762c32016c03b14ad009e1af80271d1d008e01d8b0f06922c42006c125022200344db40118c1e004200cc1291ea1003608e800c80231aac0bf400d822200641af89ab001a00444d986251b3a03b44da87d30011004608889ab001a0b440084019822200344e34013807604449a383c3006e02ba006c03b0222270c00689bb13560ce41a481611389004608889c7002203a2006c02300f60d7c0188001001a027c0a483a1074600640ef809d0036004c1e3817c803700b400d83c502f90066088813f001a02e4032400d823a05f403d80230062183c0b0800d022227140888a0100f21c9c4618799022226ac60689b2801b01ec1af8023006200041e1816100f200541688111137e0d7c042853f05ba033c6534001808605f4088803b02c2037c03480290106068493f805d001a006424483cd216218f40004043822200ec38f809f0292288402180830152017403980d909160f3c026898f04de0152018c03b027e008c018907d013e052429a808100dd00c609f822f027e019409f803b00ce008c03f803101030c1c06580828063044401180890a6a058420a871f00f600c44df807926a626aa03fc44100fa017403790b101ae339c0be407d8a22064a037c13f0222105402e80d91445019e088802302c201ec97b89bf023a01e4037815302b1008e033803b0222052c011807b06be1dcca0188970c4a26fa033c03b00f60d7c0a587730ca2031c18d806680f304440c64023823a01e4011807d027e105406f8045013e0524052809d00de06bc003809a80fb044420a80450172369203cc111138d008e08889c7023a008c037c1111355008e03d833b02ca206467980c700f201ec0b2881900de0444328809f0292010c0ac80b301a634ac08c802280f304fc088807b0676059440c8cf3137e105403c80c70ca2288c0a4407b8222) (ReplayFast.packedGroup 4 0xbc021801105ae008a008c0b115b24d0407d400d824a006400180b1003e022c00b84d5001a004c07e8093003a2b6436f934105262ae444c88a9004a0cbc9fe801114c90096042802a803b02c40458023003a021401282d7004d008e19c853f017a014c08b82b905ca010200ec32f0a7e0b4400e8ab7181a0c64a2b8ca7103e207405984b90f2a1e442148a750023493c008925c803b0a4c08440138086059c0558ace801b007c00181250162060c7ab86d700262b5c5678525001a007455380b30d6a02844128ab9117a0b5c3c8924f14c9004e0018f5703060494058853f067200e4009801c803f000c09280b1159a0ce400f81831eae3234578935320ea02cc00e8ae8803f2b3457993411dde2af41688aaa802f049400c8003000a02c48088017200e17a4011802f003e090c7d8402f808629d453293411dde014c1688a60804717a46e0821f0e86060c7ab8031201645ac0ed806101b203047d886ff04860aac1408a6514e6053c6c24017824a006400180052022041c6e08017078a026c01181831eae00c40ed802f00be016480691450502014402d4031806a01fc804402f86b20b5c864844f014d008e021801f02aa01649fe80bd0dfa403a00fc0850056025475040178032000c09280b10a7e115c03d80b3274a004c5668ad90306))) (q (ReplayFast.packedGroup 3 0x1c24a41872680130584002c001024a292c0028369024a2064825805701621f4c00140058002296a001c00301ba049400180c900d202d400740038002047400180470009000e000811d14a207440014005817e06f4001c0d50059000600c8003000a00240c0818306b21f4c0bd80cf0002032c005900703a22bec567890715d100263e98047024a05ec06780090042035c021900700a6074419f8acf007e2bf2002c0190006001409280b10a7e00340a5807700223d5c0be8159078a0f1c059945700264fdc8a286ff1572006c35189a101862b3a009c015024a02c429f81590166515c16b8a64802304940a580150162) (q (ReplayFast.packedGroup 2 0x3d5c36b8d23013a05ec6eb88bf108a22dc42b85df0a4a022c30e9375005202a40588393077610bc27784f5001612fa003c001005a002452c8d23000633f46eb40038002293c00a8a410012348c52c802d000a000c52880eb05ae2922001c00300fa22741cf80c7010e12b400386ab1186208c43e400b8ce6) (ReplayFast.packedGroup 0 0x11d00020494525812500020014016800914b2000c0578007148a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38722 : (runProg 6 (evenMask 217) (s38722,get4 s38722 0) p38722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h92 h103 h104 h108 h119 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R (R Z7781 u64 64) u108 108),(R u1 Z3 1)⟩,⟨Z1127,Z4831,Z1127,Z1127⟩,⟨Z1843,Z5653,Z1843,Z1843⟩,⟨(R Z2678 u124 124),(R Z6728 u68 68),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),(R Z5954 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2877,Z6953,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4138 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R (R Z6188 u24 24) u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),(R (R Z7269 u74 74) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨(R u80 Z1652 80),Z5375,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2512 113),(R (R Z6480 u24 24) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z7573 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7815 u104 104),(R u65 Z29 65)⟩,⟨Z1161,Z4861,Z1161,Z1161⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨Z2750,(R (R Z6811 u68 68) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z286,Z3832,Z286,Z286⟩,⟨Z1342,(R (R Z5113 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2162,(R Z5992 u68 68),Z2162,Z2162⟩,⟨(R u113 Z2928 113),(R (R Z7009 u104 104) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4165 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1507 29),Z5215,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7370 u75 75) u104 104) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z986,Z4674,Z986,Z986⟩,⟨Z1750,Z5441,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R (R Z7645 u24 24) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1200 u119 119),(R (R Z5057 u14 14) u78 78),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1969,Z5754,Z1969,Z1969⟩,⟨Z2772,(R Z6843 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R Z323 u39 39),Z3878,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 Z1390 92),(R (R Z5132 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨Z2979,(R Z7087 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4210,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1566 29),Z5272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z6402 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,(R Z7507 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u92 Z1024 92),(R (R Z4763 u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z6602 u104 104) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3424,(R (R Z7668 u24 24) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1243,(R (R Z5075 u14 14) u78 78),Z1243,Z1243⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨Z2791,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5152 u14 14) u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u60 Z2256 60),Z6118,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3006 60),(R (R Z7157 u64 64) u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z894,Z4366,Z894,Z894⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5322,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6440,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3294,(R Z7544 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1082 93),Z4794,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z5550,Z1825,Z1825⟩,⟨(R u60 Z2633 60),Z6654,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3501,(R (R Z7741 u104 104) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R (R Z7798 u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z1134,Z4839,Z1134,Z1134⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5661,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2713 113),(R Z6746 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z250,Z3811,Z250,Z250⟩,⟨(R u93 Z1293 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z5962 u68 68) u74 74),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2887 u104 104) u119 119),(R Z6970 u64 64),(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4145 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z6226 u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3066 60),(R (R Z7308 u24 24) u75 75),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z954,Z4546,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5381,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6488 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R Z7596 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7822 u64 64) u108 108),Z35⟩,⟨(R Z1170 u24 24),Z4867,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5718,Z1937,Z1937⟩,⟨Z2754,(R (R Z6820 u24 24) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R Z295 u78 78),Z3858,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1358 u74 74),(R (R Z5117 u14 14) u78 78),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6002 u68 68) u108 108),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2942,(R Z7016 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4170 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5230,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6368,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7376 u64 64) u75 75) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z993,Z4719,Z993,Z993⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6568 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,(R (R Z7653 u24 24) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z88,Z88⟩,⟨Z1231,(R (R Z5061 u14 14) u78 78),Z1231,Z1231⟩,⟨(R Z1974 u104 104),Z5760,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2776,(R Z6850 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z333 103),Z3882,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1401,(R (R Z5137 u14 14) u78 78),Z1401,Z1401⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6054 u24 24),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2991,(R (R Z7111 u24 24) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4250,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1580 93),Z5283,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6412,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3235 u64 64),(R (R Z7511 u24 24) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z1033 92),Z4770,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1799,Z5527,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R Z6610 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z154,Z3759,Z154,Z154⟩,⟨Z1247,(R (R Z5079 u14 14) u78 78),Z1247,Z1247⟩,⟨Z2046,Z5810,Z2046,Z2046⟩,⟨Z2805,(R (R Z6873 u64 64) u68 68),Z2805,Z2805⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4030,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1471 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),Z6132,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,(R (R Z7203 u24 24) u74 74),Z3018,Z3018⟩⟩,⟨⟨Z907,Z4406,Z907,Z907⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5335,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2471 80),(R Z6456 u24 24),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3304,(R Z7549 u108 108),Z3304,Z3304⟩⟩,⟨⟨Z1095,Z4803,Z1095,Z1095⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨(R u60 Z2646 60),Z6664,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3512,(R Z7748 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u65 Z21 65)⟩,⟨Z1140,Z4848,Z1140,Z1140⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5675,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2737,(R (R Z6773 u68 68) u75 75),Z2737,Z2737⟩⟩,⟨⟨Z260,Z3820,Z260,Z260⟩,⟨Z1315,(R (R Z5103 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2136,(R Z5976 u68 68),Z2136,Z2136⟩,⟨(R (R Z2891 u104 104) u119 119),(R (R Z6975 u24 24) u108 108),(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩⟩,⟨⟨Z525,(R (R Z4151 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1497 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R (R Z6245 u24 24) u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7326 u75 75),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z967,Z4563,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5401,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6534,Z2522,Z2522⟩,⟨Z3333,(R Z7612 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7831 u64 64) u108 108),(R u1 Z39 1)⟩,⟨Z1179,Z4874,Z1179,Z1179⟩,⟨Z1946,Z5723,Z1946,Z1946⟩,⟨Z2759,(R (R Z6824 u24 24) u68 68),Z2759,Z2759⟩⟩,⟨⟨(R Z299 u78 78),Z3864,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1376,(R (R Z5122 u14 14) u78 78),Z1376,Z1376⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6010 u68 68),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2953,(R (R Z7021 u64 64) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4175 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1552 u78 78),Z5245,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2363 109),Z6380,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3196,(R Z7493 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z4754 u14 14) u78 78),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1759,Z5476,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6578,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R (R (R Z7660 u24 24) u104 104) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z5066 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u103 Z2021 103),Z5779,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2780,(R (R Z6857 u68 68) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),Z3886,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5142 u14 14) u78 78),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R Z2241 u75 75),(R Z6074 u108 108),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z2995 u124 124),(R (R Z7117 u24 24) u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4298,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5297,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6422 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3247,(R Z7531 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u29 Z1050 29),Z4775,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1810 103),Z5535,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2603 113),(R Z6630 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R (R Z7678 u24 24) u119 119),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨Z1252,(R (R Z5084 u14 14) u78 78),Z1252,Z1252⟩,⟨Z2050,Z5849,Z2050,Z2050⟩,⟨Z2840,(R Z6889 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4123 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1475 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2304 45),Z6148,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3042,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z926,Z4455,Z926,Z926⟩,⟨(R u80 Z1640 80),Z5356,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2493 49),(R (R Z6464 u24 24) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3311 u124 124),Z7555,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z1116 u24 24),Z4812,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2660,(R Z6676 u119 119),Z2660,Z2660⟩,⟨Z3530,(R Z7762 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R (R Z7807 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1145,Z4855,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5700,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2746,(R Z6803 u68 68),Z2746,Z2746⟩⟩,⟨⟨Z276,Z3826,Z276,Z276⟩,⟨(R Z1329 u28 28),(R (R Z5108 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2152,(R (R Z5982 u24 24) u68 68),Z2152,Z2152⟩,⟨(R u49 Z2908 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4156 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1501 29),Z5204,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6270 u75 75),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7339 u24 24) u75 75) u119 119),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z980,Z4606,Z980,Z980⟩,⟨Z1735,Z5424,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6544 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R Z7622 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7841 u64 64),(R u1 Z43 1)⟩,⟨(R Z1196 u119 119),Z4888,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1956,Z5741,Z1956,Z1956⟩,⟨Z2768,(R Z6839 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨(R Z1383 u28 28),(R (R Z5127 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,(R Z6020 u68 68),Z2199,Z2199⟩,⟨(R u60 Z2962 60),Z7034,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4187 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1556 29),Z5262,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6392,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3205,(R Z7502 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z4758 u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z6588 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3413,(R (R Z7664 u24 24) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1239,(R (R Z5071 u14 14) u78 78),Z1239,Z1239⟩,⟨(R (R (R u103 Z2027 103) u104 104) u119 119),Z5785,(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R (R u103 Z2027 103) u104 104) u119 119)⟩,⟨Z2784,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z3980 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u92 Z1450 92),(R (R Z5147 u14 14) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u60 Z2248 60),Z6084,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3000 60),(R Z7150 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5306,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2440,Z6430,Z2440,Z2440⟩,⟨(R Z3261 u119 119),(R Z7540 u104 104),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1065,Z4787,Z1065,Z1065⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z6644 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R (R Z7686 u24 24) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3769,Z194,Z194⟩,⟨(R u29 Z1260 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2054 u39 39),Z5864,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2852,(R (R Z6920 u24 24) u75 75),Z2852,Z2852⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R (R Z4130 u14 14) u78 78),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u93 Z1484 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R Z6182 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),(R (R (R Z7265 u74 74) u104 104) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z931,Z4510,Z931,Z931⟩,⟨Z1647,Z5367,Z1647,Z1647⟩,⟨(R u113 Z2507 113),(R Z6472 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3315 u124 124),(R Z7568 u24 24),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z1121 u24 24),Z4821,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5633,Z1837,Z1837⟩,⟨Z2673,(R (R Z6719 u24 24) u68 68),Z2673,Z2673⟩,⟨Z3536,(R Z7774 u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7786 u64 64),(R u1 Z5 1)⟩,⟨Z1128,Z4836,Z1128,Z1128⟩,⟨Z1844,Z5656,Z1844,Z1844⟩,⟨(R Z2679 u124 124),(R Z6729 u68 68),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z5956 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2879,(R Z6958 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4139 u14 14) u78 78),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1489 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z6206 u74 74) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),(R (R Z7270 u74 74) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z941,Z4534,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5376,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6482 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R Z7575 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7816 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z1164,Z4862,Z1164,Z1164⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨Z2751,(R Z6815 u68 68),Z2751,Z2751⟩⟩,⟨⟨Z289,Z3833,Z289,Z289⟩,⟨(R u92 Z1344 92),(R (R Z5114 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2170,(R Z5996 u68 68),Z2170,Z2170⟩,⟨(R u113 Z2933 113),(R Z7010 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4166 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z5217,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6352,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7371 u75 75) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z988,Z4679,Z988,Z988⟩,⟨Z1751,Z5445,Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R Z6556 u119 119),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3355,(R Z7649 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,(R (R Z5058 u14 14) u78 78),Z1228,Z1228⟩,⟨(R Z1971 u104 104),Z5756,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2773,(R (R Z6847 u64 64) u68 68),Z2773,Z2773⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨(R u92 Z1391 92),(R (R Z5133 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2229,(R Z6034 u74 74),Z2229,Z2229⟩,⟨Z2982,(R Z7094 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4234,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),Z5275,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6403 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R (R Z7508 u24 24) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u92 Z1026 92),(R (R Z4764 u14 14) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u103 Z1796 103),Z5516,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),(R (R Z6604 u104 104) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3427,(R (R (R Z7669 u24 24) u108 108) u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3741,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1244,(R (R Z5076 u14 14) u78 78),Z1244,Z1244⟩,⟨Z2043,Z5803,Z2043,Z2043⟩,⟨Z2794,(R Z6869 u68 68),Z2794,Z2794⟩⟩,⟨⟨Z357,Z4011,Z357,Z357⟩,⟨(R u29 Z1468 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),(R Z6122 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3009 60),(R Z7166 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z900,Z4378,Z900,Z900⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5326,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6444,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3298,(R (R Z7545 u64 64) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1083 93),Z4798,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,Z5552,Z1826,Z1826⟩,⟨(R u60 Z2639 60),Z6656,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3503,(R Z7742 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R (R (R Z7799 u104 104) u108 108) u119 119),(R u1 Z18 1)⟩,⟨Z1135,Z4840,Z1135,Z1135⟩,⟨(R (R Z1867 u68 68) u104 104),Z5663,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z6747 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z251,Z3813,Z251,Z251⟩,⟨(R u93 Z1299 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z5966 u68 68) u75 75),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2888 u119 119),(R Z6972 u24 24),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4146 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1493 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z6232 u64 64) u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7312 u75 75) u104 104),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z959,Z4550,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5385,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R (R Z7605 u104 104) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7824 u108 108),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z4869,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,Z5719,Z1940,Z1940⟩,⟨Z2755,(R (R (R Z6821 u24 24) u68 68) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z296,Z3859,Z296,Z296⟩,⟨Z1360,(R (R Z5118 u14 14) u78 78),Z1360,Z1360⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z6004 u68 68) u108 108),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2946,(R Z7017 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4171 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5234,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R Z6370 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R (R Z7387 u64 64) u75 75),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4751 u14 14) u78 78),Z999,Z999⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6572 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3385,(R Z7654 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1232,(R (R Z5062 u14 14) u78 78),Z1232,Z1232⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,⟨Z2777,(R Z6851 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z335 103),Z3883,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1404,(R (R Z5138 u14 14) u78 78),Z1404,Z1404⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6056 u24 24),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2992,(R Z7112 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4266,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1581 93),Z5292,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6416,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,(R Z7523 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z1038 u68 68),Z4772,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1800,Z5531,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R Z6620 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,(R Z7673 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z1248,(R (R Z5081 u14 14) u78 78),Z1248,Z1248⟩,⟨Z2047,Z5841,Z2047,Z2047⟩,⟨(R Z2808 u39 39),(R (R Z6877 u64 64) u68 68),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4034,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),(R Z6138 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,(R (R Z7207 u74 74) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z908,Z4418,Z908,Z908⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5345,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2477 80),(R Z6458 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3305,(R Z7550 u108 108),Z3305,Z3305⟩⟩,⟨⟨Z1102,Z4804,Z1102,Z1102⟩,⟨Z1830,Z5580,Z1830,Z1830⟩,⟨Z2647,Z6666,Z2647,Z2647⟩,⟨Z3521,(R Z7749 u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7803 u104 104),(R u65 Z22 65)⟩,⟨Z1142,Z4849,Z1142,Z1142⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨Z2742,(R (R Z6794 u24 24) u68 68),Z2742,Z2742⟩⟩,⟨⟨Z263,Z3821,Z263,Z263⟩,⟨Z1316,(R (R Z5104 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2140,(R Z5978 u68 68),Z2140,Z2140⟩,⟨(R Z2892 u104 104),(R Z6976 u24 24),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z528,(R (R Z4152 u14 14) u78 78),Z528,Z528⟩,⟨(R u93 Z1498 93),Z5196,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R (R Z6246 u24 24) u75 75),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R (R (R Z7335 u24 24) u75 75) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z969,Z4568,Z969,Z969⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3334,(R (R Z7617 u64 64) u108 108),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7832 u64 64) u108 108),(R u1 Z40 1)⟩,⟨Z1180,Z4875,Z1180,Z1180⟩,⟨Z1947,Z5732,Z1947,Z1947⟩,⟨Z2762,(R (R Z6826 u24 24) u68 68),Z2762,Z2762⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1378,(R (R Z5123 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2189,(R Z6012 u68 68),Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z7024,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4182 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R Z2381 u78 78),Z6382,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3197,(R Z7494 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z4755 u14 14) u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1760,Z5480,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,(R (R Z7661 u24 24) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1236,(R (R Z5067 u14 14) u78 78),Z1236,Z1236⟩,⟨(R (R (R u103 Z2024 103) u104 104) u119 119),Z5781,(R (R (R u103 Z2024 103) u104 104) u119 119),(R (R (R u103 Z2024 103) u104 104) u119 119)⟩,⟨Z2781,(R (R Z6858 u68 68) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z342 103),Z3931,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u92 Z1444 92),(R (R Z5143 u14 14) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨(R Z2996 u124 124),(R Z7136 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4306,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5301,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6424 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3258 u119 119),(R Z7532 u108 108),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u29 Z1051 29),Z4777,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R Z6632 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R (R Z7683 u24 24) u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3764,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1253,(R (R Z5086 u14 14) u78 78),Z1253,Z1253⟩,⟨(R Z2051 u39 39),Z5852,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,Z6899,Z2841,Z2841⟩⟩,⟨⟨Z382,(R (R Z4126 u14 14) u78 78),Z382,Z382⟩,⟨(R u29 Z1476 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2305 45),Z6150,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3043,(R (R Z7235 u24 24) u74 74),Z3043,Z3043⟩⟩,⟨⟨Z927,Z4466,Z927,Z927⟩,⟨Z1641,Z5363,Z1641,Z1641⟩,⟨(R u49 Z2494 49),(R (R Z6466 u24 24) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3312 u124 124),(R Z7556 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z1117 u24 24),Z4814,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨Z2666,(R Z6687 u64 64),Z2666,Z2666⟩,⟨Z3531,(R (R Z7769 u104 104) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨Z1146,Z4857,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5701,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2747,(R (R Z6805 u64 64) u68 68),Z2747,Z2747⟩⟩,⟨⟨Z277,Z3827,Z277,Z277⟩,⟨(R Z1330 u28 28),(R (R Z5109 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2156,(R (R Z5983 u24 24) u68 68),Z2156,Z2156⟩,⟨Z2916,(R Z6994 u108 108),Z2916,Z2916⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4161 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1502 29),Z5206,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6274 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7340 u24 24) u75 75),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z983,Z4649,Z983,Z983⟩,⟨Z1736,Z5432,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6546,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3341,(R Z7626 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z7842 u64 64),(R u1 Z44 1)⟩,⟨(R Z1197 u119 119),Z4897,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨Z2769,(R (R Z6840 u68 68) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨(R Z1384 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2205,(R Z6022 u68 68),Z2205,Z2205⟩,⟨Z2964,(R Z7035 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z760 80),Z4190,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1557 29),Z5263,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6396,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3206,(R (R Z7504 u24 24) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1019,(R (R Z4759 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨Z2574,Z6592,Z2574,Z2574⟩,⟨Z3417,(R (R Z7665 u24 24) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1240,(R (R Z5072 u14 14) u78 78),Z1240,Z1240⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),Z5788,(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩,⟨Z2785,(R (R Z6863 u68 68) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z346 103),Z3982,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5148 u14 14) u78 78),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u60 Z2250 60),(R Z6086 u119 119),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3003 60),(R (R Z7151 u64 64) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5312,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2446,Z6432,Z2446,Z2446⟩,⟨(R Z3263 u119 119),(R Z7541 u104 104),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u93 Z1070 93),Z4789,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6648 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R (R Z7687 u24 24) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1261 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2056,Z5868,Z2056,Z2056⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6947 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4131 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1485 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z6185 u24 24) u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),(R (R Z7266 u74 74) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z932,Z4514,Z932,Z932⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5368,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u113 Z2508 113),(R Z6474 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3316 u124 124),(R (R Z7570 u24 24) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z1122,Z4824,Z1122,Z1122⟩,⟨Z1838,Z5637,Z1838,Z1838⟩,⟨(R Z2675 u124 124),(R (R Z6723 u68 68) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3538,(R (R Z7775 u64 64) u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7795 u64 64),(R u1 Z9 1)⟩,⟨Z1131,Z4837,Z1131,Z1131⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨(R Z2680 u124 124),(R (R Z6730 u64 64) u68 68),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z5958 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2881,(R Z6959 u24 24),Z2881,Z2881⟩⟩,⟨⟨Z469,(R (R Z4142 u14 14) u78 78),Z469,Z469⟩,⟨(R u93 Z1490 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6210 u74 74),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3055 60),(R (R Z7272 u74 74) u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z943,Z4536,Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5377,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6484 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R Z7576 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7818 u108 108),(R u65 Z31 65)⟩,⟨Z1167,Z4864,Z1167,Z1167⟩,⟨Z1934,Z5715,Z1934,Z1934⟩,⟨Z2752,(R (R Z6817 u64 64) u68 68),Z2752,Z2752⟩⟩,⟨⟨Z292,Z3835,Z292,Z292⟩,⟨(R u92 Z1346 92),(R (R Z5115 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2179,(R (R Z5998 u68 68) u104 104),Z2179,Z2179⟩,⟨(R u113 Z2934 113),(R Z7014 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4167 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z5223,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R Z6354 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z7372 u75 75) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z989,Z4686,Z989,Z989⟩,⟨Z1752,Z5449,Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6558,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,(R (R Z7651 u24 24) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,(R (R Z5059 u14 14) u78 78),Z1229,Z1229⟩,⟨(R Z1972 u104 104),Z5757,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2774,(R (R Z6848 u68 68) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u103 Z330 103),Z3880,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u92 Z1393 92),(R (R Z5134 u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2232,(R Z6036 u74 74),Z2232,Z2232⟩,⟨Z2989,(R Z7095 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4239,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1568 29),Z5278,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6404 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3233 u64 64),(R Z7509 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1028,(R (R Z4766 u14 14) u78 78),Z1028,Z1028⟩,⟨(R u103 Z1797 103),Z5521,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),(R Z6606 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3428,(R (R Z7670 u24 24) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,⟨Z1245,(R (R Z5077 u14 14) u78 78),Z1245,Z1245⟩,⟨Z2044,Z5807,Z2044,Z2044⟩,⟨Z2796,(R Z6871 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z360,Z4014,Z360,Z360⟩,⟨(R u29 Z1469 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R Z6124 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3011,(R Z7171 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z901,Z4386,Z901,Z901⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5329,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3299,(R Z7546 u108 108),Z3299,Z3299⟩⟩,⟨⟨(R u93 Z1088 93),Z4799,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1827,Z5554,Z1827,Z1827⟩,⟨(R u60 Z2643 60),(R Z6660 u119 119),(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3505,(R Z7743 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z7800 u104 104) u108 108),(R u65 Z19 65)⟩,⟨Z1137,Z4842,Z1137,Z1137⟩,⟨(R (R Z1868 u68 68) u108 108),Z5666,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2731 u119 119),(R (R (R Z6752 u24 24) u68 68) u74 74),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z257,Z3816,Z257,Z257⟩,⟨Z1304,(R (R Z5101 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R (R Z5968 u68 68) u75 75),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u104 104) u119 119),(R Z6973 u24 24),(R (R Z2889 u104 104) u119 119),(R (R Z2889 u104 104) u119 119)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4147 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z6242 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7314 u75 75),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z960,Z4553,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5397,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6491 u24 24) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z7606 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R (R Z7826 u64 64) u108 108),(R u1 Z37 1)⟩,⟨(R Z1173 u24 24),Z4871,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨Z2756,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R Z297 u78 78),Z3860,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1374,(R (R Z5120 u14 14) u78 78),Z1374,Z1374⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6006 u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u60 Z2947 60),(R Z7019 u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4172 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5237,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z6372 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,(R (R Z7391 u64 64) u75 75),Z3183,Z3183⟩⟩,⟨⟨Z1005,(R (R Z4752 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1757,Z5468,Z1757,Z1757⟩,⟨(R u113 Z2552 113),(R Z6574 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,(R Z7657 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1233,(R (R Z5063 u14 14) u78 78),Z1233,Z1233⟩,⟨(R Z1976 u104 104),Z5774,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2778,(R (R Z6855 u64 64) u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z336 103),Z3884,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1412 u75 75),(R (R Z5139 u14 14) u78 78),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R Z2239 u75 75) u108 108),Z6064,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R Z2993 u124 124),(R Z7115 u24 24),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z830,Z4270,Z830,Z830⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),(R Z6418 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,(R Z7524 u108 108),Z3243,Z3243⟩⟩,⟨⟨Z1042,Z4773,Z1042,Z1042⟩,⟨(R u103 Z1808 103),Z5532,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3464,(R (R Z7674 u24 24) u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1249,(R (R Z5082 u14 14) u78 78),Z1249,Z1249⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨Z2809,(R (R (R Z6880 u64 64) u68 68) u119 119),Z2809,Z2809⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4043,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),(R Z6142 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,(R (R Z7215 u24 24) u74 74),Z3038,Z3038⟩⟩,⟨⟨Z921,Z4426,Z921,Z921⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5350,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6460 u24 24),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3306,(R (R Z7551 u64 64) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z1114,Z4809,Z1114,Z1114⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R u60 Z2648 60),(R Z6672 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3527,(R (R Z7753 u64 64) u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7805 u104 104),(R u65 Z23 65)⟩,⟨Z1143,Z4850,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5689,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,(R (R Z6798 u68 68) u104 104),Z2743,Z2743⟩⟩,⟨⟨Z266,Z3823,Z266,Z266⟩,⟨Z1327,(R (R Z5105 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2150,(R Z5980 u68 68),Z2150,Z2150⟩,⟨Z2893,(R Z6979 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z529,(R (R Z4154 u14 14) u78 78),Z529,Z529⟩,⟨(R u93 Z1499 93),Z5197,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R (R Z6247 u24 24) u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7336 u24 24) u75 75) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z970,Z4575,Z970,Z970⟩,⟨Z1723,Z5410,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z6538 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,Z7620,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7834,(R u1 Z41 1)⟩,⟨Z1186,Z4883,Z1186,Z1186⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨Z2763,(R (R Z6827 u24 24) u68 68),Z2763,Z2763⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨Z1380,(R (R Z5125 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2197,(R (R Z6014 u68 68) u119 119),Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z7025,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4183 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5257,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨Z3198,Z7498,Z3198,Z3198⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4756 u14 14) u78 78),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6582,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R (R Z7662 u24 24) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1237,(R (R Z5068 u14 14) u78 78),Z1237,Z1237⟩,⟨(R (R u103 Z2025 103) u104 104),Z5782,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2782,(R (R Z6860 u68 68) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z343,(R (R Z3978 u14 14) u78 78),Z343,Z343⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5144 u14 14) u78 78),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u60 Z2245 60),Z6080,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2998 u124 124),(R (R Z7145 u104 104) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4310,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5302,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6426,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3259 u119 119),(R Z7538 u64 64),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u29 Z1056 29),Z4782,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z6634 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,(R (R (R Z7684 u24 24) u64 64) u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3765,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1254,(R (R Z5087 u14 14) u78 78),Z1254,Z1254⟩,⟨(R Z2052 u39 39),Z5853,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2843,(R (R Z6905 u24 24) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4127 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1477 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6152,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3044,(R (R Z7236 u24 24) u74 74),Z3044,Z3044⟩⟩,⟨⟨Z928,Z4470,Z928,Z928⟩,⟨(R u80 Z1642 80),Z5364,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2505 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3313 u124 124),(R Z7560 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z1118 u24 24),Z4815,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1835,Z5615,Z1835,Z1835⟩,⟨Z2667,(R Z6708 u64 64),Z2667,Z2667⟩,⟨Z3533,(R Z7770 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R (R Z7811 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z1147,Z4858,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5708,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2748,(R (R Z6806 u24 24) u68 68),Z2748,Z2748⟩⟩,⟨⟨Z283,Z3829,Z283,Z283⟩,⟨(R u92 Z1335 92),(R (R Z5110 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2157,(R (R Z5984 u24 24) u68 68),Z2157,Z2157⟩,⟨(R u113 Z2921 113),(R Z7000 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4162 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1504 29),Z5212,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R Z6286 u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z984,Z4650,Z984,Z984⟩,⟨Z1737,Z5438,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R (R Z7629 u64 64) u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R (R Z7845 u64 64) u119 119),(R u1 Z45 1)⟩,⟨(R Z1198 u119 119),Z4899,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1967,Z5746,Z1967,Z1967⟩,⟨Z2770,(R (R Z6841 u68 68) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,⟨(R Z1385 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2209,(R Z6024 u68 68),Z2209,Z2209⟩,⟨Z2965,(R (R Z7056 u24 24) u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z776 u75 75),Z4199,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1564 29),Z5267,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z6400 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3207,(R (R Z7505 u24 24) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u92 Z1020 92),(R (R Z4761 u14 14) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1787 u39 39),Z5499,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6596,Z2575,Z2575⟩,⟨Z3420,(R (R (R Z7666 u24 24) u64 64) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1241,(R (R Z5073 u14 14) u78 78),Z1241,Z1241⟩,⟨(R (R u103 Z2029 103) u119 119),Z5800,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨Z2786,(R (R Z6864 u68 68) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z347,Z3986,Z347,Z347⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5150 u14 14) u78 78),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2253,Z6094,Z2253,Z2253⟩,⟨(R u60 Z3004 60),(R Z7152 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5316,Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R Z6436 u119 119),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3292,(R (R Z7542 u104 104) u119 119),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1076 93),Z4790,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,Z5544,Z1823,Z1823⟩,⟨(R Z2626 u119 119),(R (R Z6651 u64 64) u108 108),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3498,(R Z7733 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,Z5935,Z2083,Z2083⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6951 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4134 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R Z6186 u24 24) u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),(R (R Z7267 u74 74) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z933,Z4518,Z933,Z933⟩,⟨(R u92 Z1650 92),Z5371,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2510 113),(R Z6476 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R (R Z7571 u24 24) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z1124,Z4825,Z1124,Z1124⟩,⟨Z1839,Z5645,Z1839,Z1839⟩,⟨(R Z2676 u124 124),(R (R Z6724 u68 68) u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3540,(R Z7776 u108 108),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R (R Z7797 u104 104) u108 108),(R u1 Z11 1)⟩,⟨Z1133,Z4838,Z1133,Z1133⟩,⟨(R (R Z1865 u104 104) u108 108),Z5658,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6736 u24 24) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z5960 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2884,Z6969,Z2884,Z2884⟩⟩,⟨⟨Z479,(R (R Z4143 u14 14) u78 78),Z479,Z479⟩,⟨(R u93 Z1491 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R Z6216 u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3060 60),(R (R Z7286 u64 64) u74 74),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z953,Z4538,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5378,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6486 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,(R (R Z7577 u24 24) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7820 u108 108),(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),Z4866,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨Z2753,(R (R Z6819 u24 24) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u78 78),Z3854,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1348 92),(R (R Z5116 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2183 u108 108),(R (R Z6000 u68 68) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4169 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),Z5229,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R Z6356 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3180 u64 64),(R (R Z7375 u75 75) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z992,Z4706,Z992,Z992⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6562,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R (R Z7652 u24 24) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3677,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1230,(R (R Z5060 u14 14) u78 78),Z1230,Z1230⟩,⟨(R Z1973 u104 104),Z5759,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2775,(R (R Z6849 u68 68) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R u92 Z1395 92),(R (R Z5136 u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2236 u108 108),Z6050,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,(R (R Z7110 u24 24) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4246,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1569 29),Z5280,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6410,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R Z7510 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u92 Z1030 92),(R (R Z4767 u14 14) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u103 Z1798 103),Z5522,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R Z6608 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,(R (R Z7671 u24 24) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z153,Z3758,Z153,Z153⟩,⟨Z1246,(R (R Z5078 u14 14) u78 78),Z1246,Z1246⟩,⟨Z2045,Z5809,Z2045,Z2045⟩,⟨Z2802,(R Z6872 u68 68),Z2802,Z2802⟩⟩,⟨⟨Z366,Z4023,Z366,Z366⟩,⟨(R u29 Z1470 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6130,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3016,(R (R (R Z7176 u24 24) u74 74) u75 75),Z3016,Z3016⟩⟩,⟨⟨Z906,Z4402,Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5330,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6454 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3300,(R (R Z7548 u108 108) u119 119),Z3300,Z3300⟩⟩,⟨⟨Z1091,Z4800,Z1091,Z1091⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨(R u60 Z2645 60),Z6662,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3506,(R (R Z7747 u64 64) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R (R Z7801 u104 104) u108 108),(R u65 Z20 65)⟩,⟨Z1139,Z4844,Z1139,Z1139⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5667,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2734,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2734,Z2734⟩⟩,⟨⟨Z259,Z3818,Z259,Z259⟩,⟨Z1307,(R (R Z5102 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2133,(R Z5974 u68 68),Z2133,Z2133⟩,⟨(R (R Z2890 u104 104) u119 119),(R (R Z6974 u24 24) u104 104),(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩⟩,⟨⟨Z524,(R (R Z4149 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1496 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z6244 u75 75),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7324 u75 75) u104 104),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z962,Z4562,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,(R (R Z7611 u64 64) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R (R Z7829 u64 64) u108 108) u119 119),(R u1 Z38 1)⟩,⟨Z1175,Z4872,Z1175,Z1175⟩,⟨Z1945,Z5721,Z1945,Z1945⟩,⟨Z2757,(R (R Z6823 u24 24) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R Z298 u78 78),Z3861,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1375,(R (R Z5121 u14 14) u78 78),Z1375,Z1375⟩,⟨(R Z2187 u74 74),(R Z6008 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u60 Z2950 60),(R Z7020 u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z724,(R (R Z4174 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1535 93),Z5240,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6378,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3195,(R Z7489 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z4753 u14 14) u78 78),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1758,Z5472,Z1758,Z1758⟩,⟨(R u113 Z2553 113),(R Z6576 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,(R (R Z7659 u24 24) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1234,(R (R Z5064 u14 14) u78 78),Z1234,Z1234⟩,⟨(R u103 Z2016 103),Z5777,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,(R (R (R Z6856 u68 68) u104 104) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z340,Z3885,Z340,Z340⟩,⟨(R u92 Z1441 92),(R (R Z5141 u14 14) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6070 u104 104),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R Z2994 u124 124),(R Z7116 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4290,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5296,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),(R Z6420 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3244,(R Z7530 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u29 Z1044 29),Z4774,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5533,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,(R (R Z7677 u24 24) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3762,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1251,(R (R Z5083 u14 14) u78 78),Z1251,Z1251⟩,⟨Z2049,Z5845,Z2049,Z2049⟩,⟨(R Z2810 u39 39),(R (R Z6882 u64 64) u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4122 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6146,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,(R (R (R Z7230 u24 24) u74 74) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z922,Z4450,Z922,Z922⟩,⟨(R u92 Z1639 92),Z5352,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u49 Z2490 49),(R (R Z6462 u24 24) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3310,Z7554,Z3310,Z3310⟩⟩,⟨⟨Z1115,Z4811,Z1115,Z1115⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨Z2651,(R Z6674 u119 119),Z2651,Z2651⟩,⟨Z3528,(R Z7758 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7806 u104 104),(R u65 Z24 65)⟩,⟨Z1144,Z4852,Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z5693,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2744,(R (R Z6799 u68 68) u108 108),Z2744,Z2744⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨(R Z1328 u28 28),(R (R Z5106 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2151,(R (R Z5981 u24 24) u68 68),Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R Z6980 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,(R (R Z4155 u14 14) u78 78),Z531,Z531⟩,⟨Z1500,Z5198,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z6266 u75 75) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7337 u24 24) u75 75),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z979,Z4587,Z979,Z979⟩,⟨Z1727,Z5411,Z1727,Z1727⟩,⟨(R u49 Z2525 49),(R Z6542 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z7621,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R (R Z7839 u64 64) u119 119),(R u1 Z42 1)⟩,⟨Z1195,Z4887,Z1195,Z1195⟩,⟨Z1950,Z5738,Z1950,Z1950⟩,⟨Z2764,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2764,Z2764⟩⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,⟨(R Z1382 u28 28),(R (R Z5126 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2198,(R (R Z6016 u68 68) u119 119),Z2198,Z2198⟩,⟨(R u60 Z2961 60),(R Z7030 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z750,(R (R Z4186 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1555 29),Z5258,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z6388 u119 119),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3199,(R Z7500 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z1016,(R (R Z4757 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6584,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3412,(R (R (R Z7663 u24 24) u104 104) u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1238,(R (R Z5069 u14 14) u78 78),Z1238,Z1238⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),Z5784,(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,⟨Z2783,(R (R Z6861 u68 68) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z3979 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5146 u14 14) u78 78),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨Z2999,(R Z7146 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5305,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6428,Z2435,Z2435⟩,⟨Z3260,(R (R Z7539 u104 104) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1057 29),Z4783,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,Z5540,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z6642 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z7685 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3767,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),Z5856,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2846,(R Z6915 u74 74),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4129 u14 14) u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1483 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2309 45),Z6158,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3045,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3045,Z3045⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5366,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2506 113),(R Z6470 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3314,(R (R Z7563 u64 64) u119 119),Z3314,Z3314⟩⟩,⟨⟨(R Z1119 u24 24),Z4819,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z5620,Z1836,Z1836⟩,⟨Z2670,(R Z6712 u64 64),Z2670,Z2670⟩,⟨Z3534,(R Z7771 u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R (R (R Z7814 u64 64) u104 104) u119 119),(R u65 Z28 65)⟩,⟨Z1148,Z4859,Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5710,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,(R (R Z6810 u68 68) u104 104),Z2749,Z2749⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨(R u92 Z1337 92),(R (R Z5111 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2159,(R Z5990 u68 68),Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R Z7002 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4163 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1505 29),Z5213,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R (R Z6292 u64 64) u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7362 u75 75) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z985,Z4670,Z985,Z985⟩,⟨Z1749,Z5439,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R (R Z7644 u24 24) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z61,Z3656,(R Z7852 u64 64),Z61⟩,⟨(R Z1199 u119 119),Z4903,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1968,Z5748,Z1968,Z1968⟩,⟨Z2771,(R Z6842 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨(R u92 Z1388 92),(R (R Z5131 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2210,(R (R Z6028 u64 64) u68 68),Z2210,Z2210⟩,⟨Z2978,(R (R Z7060 u75 75) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4206,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1565 29),Z5271,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z6401 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3208,(R Z7506 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z1022,(R (R Z4762 u14 14) u78 78),Z1022,Z1022⟩,⟨(R Z1788 u39 39),Z5501,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6600 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3422,(R (R Z7667 u24 24) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,(R (R Z5074 u14 14) u78 78),Z1242,Z1242⟩,⟨Z2041,Z5801,Z2041,Z2041⟩,⟨Z2789,(R (R Z6866 u68 68) u108 108),Z2789,Z2789⟩⟩,⟨⟨Z353,Z3990,Z353,Z353⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5151 u14 14) u78 78),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u60 Z2254 60),(R Z6102 u74 74),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3005 60),(R Z7155 u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨Z1606,Z5318,Z1606,Z1606⟩,⟨(R Z2457 u16 16),Z6438,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3293,(R Z7543 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1077 93),Z4792,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5546,Z1824,Z1824⟩,⟨Z2628,(R (R Z6652 u64 64) u108 108),Z2628,Z2628⟩,⟨Z3500,(R Z7734 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1267 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),(R Z5938 u119 119),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6952 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4137 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1487 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R (R Z6187 u24 24) u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R (R (R Z7268 u74 74) u104 104) u119 119),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z934,Z4526,Z934,Z934⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5373,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2511 113),(R (R Z6478 u24 24) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R Z7572 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z1125,Z4827,Z1125,Z1125⟩,⟨Z1841,Z5646,Z1841,Z1841⟩,⟨Z2677,(R Z6725 u68 68),Z2677,Z2677⟩,⟨Z3564,(R Z7777 u108 108),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38722 ok38722)
