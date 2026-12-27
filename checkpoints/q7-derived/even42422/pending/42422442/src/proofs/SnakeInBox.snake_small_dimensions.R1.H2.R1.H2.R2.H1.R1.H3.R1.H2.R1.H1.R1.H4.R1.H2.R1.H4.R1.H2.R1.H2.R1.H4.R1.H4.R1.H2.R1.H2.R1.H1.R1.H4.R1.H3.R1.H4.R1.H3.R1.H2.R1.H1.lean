import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s27130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 8707755023276515573828) (lf 57349)) (node (lf 7046832137) (lf 7084360451406527102992) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874249) (lf 1130534358420930582) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 1062926486464200716) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174032212100) (lf 3441021) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 1135006070465789976) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 1130533264412213352) (lf 7718232147) (lf 7718232147)) (node (lf 15973810384) (lf 7969822183543728963604) (lf 15973810384) (lf 15973810384))) (node (node (lf 114358941237388) (lf 123151745048600) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653868811560468630) (lf 918829986596061230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 8707610875103090622472) (lf 122609976533143) (lf 122609976533143)) (node (lf 134155989614776) (lf 9002758795676143108132) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14899724430) (lf 116553870278723) (lf 14899724430) (lf 14899724430)) (node (lf 2089151) (lf 9371900864724097204300) (lf 2089151) (lf 2089151)) (node (lf 8523604055) (lf 639588116121894924) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 7969885243834116915238) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3490135) (lf 8707908145663846449220) (lf 1335435)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 138001997414448) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 747675612059320334) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489029) (lf 107212047581200) (lf 5167489029) (lf 5167489029)) (node (lf 31339638464533) (lf 112155286896664) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 8559919828922833928200) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798452) (lf 7969930269934786052116) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5704687637) (lf 1135014320024813612) (lf 5704687637) (lf 5704687637)) (node (lf 105565532897460) (lf 8265060178308352278580) (lf 105565532897460) (lf 105565532897460)) (node (lf 48933972287513) (lf 7969822176946659196936) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852565098911132447113276) (lf 8560118002699601379364) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1130533257969762312) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 8560027917512914272268) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522861) (lf 1044926381605847078) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 9076843028238220197958) (lf 11074117765)) (node (lf 1062952877763625100) (lf 8265105194513416765456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 891820486613844036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845590572) (lf 8781325800401094754324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448974183116652550) (lf 954870333050617872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 1135024762163740696) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 8559955857719852957704) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 882787994900496406) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 9298167919530025418806) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 7969885227341442498568) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 8781587017975575740452) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1130485979371716622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 972854491231944716) (lf 1925351) (lf 1925351)) (node (lf 3473719) (lf 972886377069330480) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 9076843038133824847960) (lf 11208302727)) (node (lf 1071961176664260774) (lf 810743593928343576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 1130534361642156102) (lf 1712209) (lf 1712209)) (node (lf 8523735147) (lf 7674593213570546450452) (lf 8523735147) (lf 8523735147))) (node (node (lf 5435957263) (lf 100060054863896) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 963864884029227052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 738665108900970504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323383) (lf 8781541974282720559126) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1677893641) (lf 954870336271843392) (lf 1677893641) (lf 1677893641)) (node (lf 1135012671898681516) (lf 8265105220901695832128) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761941) (lf 8781623031379431981064) (lf 761941) (lf 761941)) (node (lf 3326211) (lf 972868784883105830) (lf 3326211) (lf 3326211))) (node (node (lf 2617548809) (lf 1134986279256260624) (lf 2617548809) (lf 2617548809)) (node (lf 57729259987013) (lf 1130517865612050452) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 7969885229540465754124) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 8560172056890246201400) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 7969930296323065118788) (lf 155659)) (node (lf 3154485291) (lf 7896017190651223769104) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 137999849750566) (lf 630859) (lf 630859)) (node (lf 7986798663) (lf 6125057700878335901710) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 918834384642424856) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 138004279591016) (lf 14295916691) (lf 14295916691)) (node (lf 7852679251) (lf 7305793440084505690132) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 138549404860440) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 8265105211006091182126) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 828737101985349640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007731) (lf 891802890870849572) (lf 1007731) (lf 1007731))) (node (node (lf 794649) (lf 123156241842248) (lf 794649) (lf 794649)) (node (lf 70922862534705) (lf 1130480481410842632) (lf 70922862534705) (lf 70922862534705)) (node (lf 1843423) (lf 6051198665889813790732) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 7969930279830390702118) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7969930297422576746566) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 954842291477479440) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 138004547862576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908965) (lf 1062927584633159694) (lf 1908965) (lf 1908965))) (node (node (lf 112709673787531) (lf 783705504496336912) (lf 112709673787531) (lf 112709673787531)) (node (lf 93089501971846011145191444) (lf 138546787188760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 630578723212591112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662517) (lf 9076770943156391444500) (lf 16443662517) (lf 16443662517))) (node (node (lf 98966046916740) (lf 1008901984982138926) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564861) (lf 9298167918430513791028) (lf 1564861) (lf 1564861)) (node (lf 12691792317210304249880) (lf 9002839845076273135624) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1139548161054572732) (lf 7969876235535350530084) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 137997837139976) (lf 1663171) (lf 1663171)) (node (lf 123709958062288) (lf 747674507178983436) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457327) (lf 891813885987192880) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 1071965571556163654) (lf 13221798021)) (node (lf 61026184060967) (lf 9372080975723843518480) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436432455) (lf 1130531062973005892) (lf 5436432455) (lf 5436432455)) (node (lf 15906726061) (lf 738671705970737172) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745239183) (lf 1008885487811190800) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 1144052852273938456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 675614714117668872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13798732086116386390070) (lf 7305739397988488773654) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 963875879145504832) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 9002902895471056437256) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 8560262117887677497380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724199943) (lf 1144052854756982908) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839069255) (lf 1130511268139532302) (lf 5839069255) (lf 5839069255)) (node (lf 1925315) (lf 1107962482066325516) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 1044949469739221040) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3211639) (lf 1108015259296120940) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 918829986595848216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 138001997889606) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 747678910594203668) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 107215269134360) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 8265060173910305767468) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 7674584199774221926408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896633) (lf 8560226081394077073430) (lf 16577896633) (lf 16577896633))) (node (node (lf 48929945329673) (lf 1008911876090232867) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 9371954901322555981888) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 8707908112678497615880) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 91268055433254) (lf 3514795) (lf 3514795))) (node (node (lf 7046832167) (lf 7084324422609508073488) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453641) (lf 1130534358286712852) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 9002902897670079692812) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 891813889879621688) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 9002947964452679057476) (lf 1204357)) (node (lf 11611234443) (lf 7084369458605781860368) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1130517866820010022) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 7305649321597894688782) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 3473791) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8929043885775664726162) (lf 1144014369366392856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 5239505895649074839560) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 9002893894868871446548) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 139646432993304) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 819754093060210740) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 972852292208689160) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1062939679261065252) (lf 2056435) (lf 2056435))) (node (node (lf 4362280977) (lf 138551552344136) (lf 4362280977) (lf 4362280977)) (node (lf 106115624304824) (lf 1130494775062216712) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 8559955859918876213260) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 8560262118987189125158) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 9002947965552190685254) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 1143993478645612560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1130511270958104632) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 9076861011850404134926) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 878307490117713936) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 1008918473160097816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 6051198663690790535176) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549813) (lf 738672805482364950) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087049461892) (lf 864790095440904244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 15101272277) (lf 7969876220142187741192) (lf 15101272277) (lf 15101272277)) (node (lf 70927023792239) (lf 7674737337554715590692) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 99517413499013) (lf 1144030866671910996) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 1130511268005314572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942183) (lf 7969741114352389636108) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 101163660148784) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 9076770976141740277840) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 864785690750451736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747471) (lf 1130538759554515012) (lf 7449747471) (lf 7449747471)) (node (lf 16980484301) (lf 7674584206371291693076) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 1143993478645571600) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 7674521149379438624776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 828744803398647830) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 105564055601216) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 7896125303430559924288) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967398977738) (lf 8560226073697495678984) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 70926889394241) (lf 9076843009546522525732) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 127005875364007) (lf 810727101253746704) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 1130533258372415502) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 8781478918390379118604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 118755846455344) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 1135002771930857496) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 1130534362313244752) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 972858889278455828) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398537) (lf 112161125400600) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 9371954890327439704108) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 738665114269679624) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443580633) (lf 9076861016248450646038) (lf 16443580633) (lf 16443580633))) (node (node (lf 5973155865) (lf 1135012670153392192) (lf 5973155865) (lf 5973155865)) (node (lf 12953575599) (lf 1135023662652096584) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 8781713103371979554824) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 828753599491670054) (lf 3260681) (lf 3260681))) (node (node (lf 3825606693) (lf 7895981161854204739600) (lf 3825606693) (lf 3825606693)) (node (lf 48933703852101) (lf 1130493676490096662) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 9002947933666353479692) (lf 15906676901) (lf 15906676901)) (node (lf 3408201) (lf 1044936277210497080) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 8707836088069808390212) (lf 1204359)) (node (lf 8633859947400709554314) (lf 864770298124697616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 1130534359494672422) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 9002749776382260445198) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020038157) (lf 3211649) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864371) (lf 963875879145439256) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 630578717843881992) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415221) (lf 8707754996888236507156) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556974613) (lf 864785697394393132) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719541) (lf 954862082686779444) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348761) (lf 74775381016584) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366077) (lf 90168543805476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 963882476215304259) (lf 303139) (lf 303139)) (node (lf 12953567416) (lf 1130512367248523272) (lf 12953567416) (lf 12953567416)) (node (lf 8657838161) (lf 6125057699778824273932) (lf 8657838161) (lf 8657838161)) (node (lf 3375405) (lf 9076770953051996094502) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 8707836089169320017990) (lf 10000343173)) (node (lf 1062952877763674276) (lf 9298077826646756917264) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 1130531062167699512) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 7305586274501646270484) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 918813493921603600) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 1008922871206674456) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 7231790284410349322248) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 747680004737122326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777027746147745798) (lf 1008905283517022260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056371) (lf 1135007169977581622) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 9002893888271801679880) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747966) (lf 891802894763343908) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1026919682631049378) (lf 1144031961552699459) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377247941) (lf 1130522263121756172) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 828739301008605196) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 1044942872669356080) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 1044949471350030416) (lf 4764917767)) (node (lf 131403384971407) (lf 963864884028997656) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322848423588385046542) (lf 1130522267014070342) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127590573) (lf 738671711339446292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973577) (lf 95668450738200) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 7896071249239915102252) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 8781325793804024987656) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 882787998927192086) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 918839882200670272) (lf 5972893719) (lf 5972893719)) (node (lf 16980123837) (lf 7896161332227578953792) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 9076734907762302648328) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 1107975676877520932) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981061849222) (lf 918813493921251344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1130504671472320532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 7969876222341210996748) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1108015258624950320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899151881) (lf 3219847) (lf 4899151881) (lf 4899151881)) (node (lf 3288702993) (lf 98960878764056) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1130531064315183192) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 81372450783252) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059465) (lf 116553870237720) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 9371765740242601426990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 7305658325498614562824) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306680024) (lf 7674593222366639472676) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1279072875734794252) (lf 1144019866924638272) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564855) (lf 1135030259721961544) (lf 1564855) (lf 1564855)) (node (lf 6510338135) (lf 1071931486695702536) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 8707745999584586399782) (lf 3244303) (lf 3244303))) (node (node (lf 7046897701) (lf 7084333429808762830864) (lf 7046897701) (lf 7046897701)) (node (lf 48933166948361) (lf 1130511268676403222) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 8707908114877520871436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440973) (lf 1098979472739041336) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 9002902928456405270596) (lf 155653)) (node (lf 7046897673) (lf 810727102596153360) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 1130537656955863062) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 9003083041655174840332) (lf 7047274535) (lf 7047274535))) (node (node (lf 9195012228) (lf 3473789) (lf 9195012228) (lf 9195012228)) (node (lf 3691405331) (lf 1144013269854748696) (lf 3691405331) (lf 3691405331)) (node (lf 5839151123) (lf 1130534363923857512) (lf 5839151123) (lf 5839151123)) (node (lf 15839592656) (lf 8560117993903508357140) (lf 15839592656) (lf 15839592656))) (node (node (lf 114358941237384) (lf 123156241842200) (lf 114358941237384) (lf 114358941237384)) (node (lf 1515577) (lf 954858784151896110) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 8781397851398063046664) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 747687706687225892) (lf 2056315) (lf 2056315))) (node (node (lf 122058542596238) (lf 116561319460936) (lf 122058542596238) (lf 122058542596238)) (node (lf 1581121) (lf 9298167931624653324364) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 7674485122781442850828) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 8560181054193896308774) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3178841) (lf 9076843027138708570180) (lf 1597579)) (node (lf 26941055082509) (lf 9298023783451228373008) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 138002668585008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 936826793187737614) (lf 1908841) (lf 1908841))) (node (node (lf 5167751181) (lf 774708755769425936) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 116553870278680) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 8707493781512778776584) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 8560226080294565445652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 1144021519279570988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516147) (lf 7896161325630509187124) (lf 516147) (lf 516147)) (node (lf 53332287234073) (lf 8560117987306438590472) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664527037) (lf 828752499980042276) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 1144026463994478659) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1130534357481406472) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 8707601870102859120652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359023) (lf 9076861025044543668262) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 1044943973791891526) (lf 13221601413)) (node (lf 1433647) (lf 9298122862643030704144) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1130512371275055172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 9076473705580984451092) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956875) (lf 963849490866397200) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 1144031961552699416) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 8707529810309797806088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975260759) (lf 972859988790083606) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429642899) (lf 864791188510081078) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 9371954895824997842998) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 8560181037701221892104) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 9002947946860493013028) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3691372583) (lf 1144037459110920259) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276495052932) (lf 1130494775464869902) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 1044912086343614476) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 1044943972181000240) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 9076861052532334362712) (lf 13355786375)) (node (lf 1071952929991475342) (lf 819750793317302296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 1130537660177088582) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 7969741118750436147220) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140957193) (lf 105557411520536) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 1008900880974020652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 6789140484234552836104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372058511608756486326) (lf 9002902903167637831702) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410069) (lf 963875884313002048) (lf 3825410069) (lf 3825410069)) (node (lf 4362592311) (lf 9298122889031309770816) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 9002983960264349253640) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1044926379994775590) (lf 3350935) (lf 3350935))) (node (node (lf 7046750245) (lf 1143993478645219344) (lf 7046750245) (lf 7046750245)) (node (lf 40136939708425) (lf 1130522263658627092) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 8560181039900245147660) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 882806690624864312) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 8560226106682844512324) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 8264952072126085890064) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 1130511269750145062) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 738668407435853838) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 963870381587218456) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1130534364192292972) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 7674728321559367811092) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 138546787147800) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 9298167915131978907694) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 882780298319101960) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007723) (lf 936838887815643172) (lf 1007723) (lf 1007723))) (node (node (lf 532497) (lf 123158389325896) (lf 532497) (lf 532497)) (node (lf 8657575993) (lf 1130481580922486792) (lf 8657575993) (lf 8657575993)) (node (lf 17114587351) (lf 666609713886167052) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 8560226090190170095654) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3359067) (lf 8560226107782356140102) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 963849490866438160) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114897932) (lf 138004682096688) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 78073915899918) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 810737552788455440) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 139646433034264) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 7231763262812585050120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 9076843000750429503508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558232961156) (lf 1008901980485607470) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548467) (lf 9371954894725486215220) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 828737106817253384) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548160517701820) (lf 8560172045895129923620) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3557138469) (lf 1135023662652096579) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 1130481581190922252) (lf 1728707) (lf 1728707)) (node (lf 123709823844560) (lf 7231871351402665394188) (lf 123709823844560) (lf 123709823844560)) (node (lf 3506479) (lf 936849882931986480) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 1098987169320435782) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 783720896249823256) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436432399) (lf 1130533261996294212) (lf 5436432399) (lf 5436432399)) (node (lf 16980484325) (lf 6789140490831622602772) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 6789077433839769534472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 7674674279463350894614) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870385950048390) (lf 1008906378532118582) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499765) (lf 1008911876090298432) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 9076689871766028861448) (lf 1728715) (lf 1728715)) (node (lf 70927023841377) (lf 8707836070477622345764) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 56628540203047) (lf 1144052856904466556) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912925767) (lf 1130512367651176462) (lf 6912925767) (lf 6912925767)) (node (lf 1925283) (lf 76974404272140) (lf 1925283) (lf 1925283)) (node (lf 3440955) (lf 114357799878704) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3228023) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 954858784151683096) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1130522267685158992) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 882786895388868628) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 10939334680) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 8265096202707324796972) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 7969732104954111623176) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798361) (lf 9076734915458884042774) (lf 16577798361) (lf 16577798361))) (node (node (lf 48932092846101) (lf 1008911880586788928) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341879) (lf 9372081002112122585152) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 9003056017858387312648) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567))) (node (node (lf 3825524745) (lf 774698305577123856) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745223) (lf 1130537656821645332) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 891789700623810572) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 8560226100085774745656) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 9076734940747651481668) (lf 1335429)) (node (lf 15772000427) (lf 819734301850910736) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 1130522264866586662) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 7674584203072756809742) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 105557948629016) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9076680871163843870740) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788350218387) (lf 139651063988248) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639449) (lf 8264961099116549947444) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 1044909887320358920) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 1071946878650023972) (lf 2056427) (lf 2056427))) (node (node (lf 6509764625) (lf 139646433034307) (lf 6509764625) (lf 6509764625)) (node (lf 106115624304824) (lf 137997836484616) (lf 106115624304824) (lf 106115624304824)) (node (lf 8657838175) (lf 8781316788803793485836) (lf 8657838175) (lf 8657838175)) (node (lf 3260711) (lf 8707836071577133973542) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9076734941847163109446) (lf 4630683653)) (node (lf 103915460010125) (lf 7822338300747308433424) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1130512370469748792) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 675621311187435540) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 89619861930000) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 1135019264605519896) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 6124985639985762959368) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 7305649325995941199894) (lf 16443547861) (lf 16443547861))) (node (node (lf 116560313360516) (lf 864790088998453300) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564843) (lf 954863182198407222) (lf 1564843) (lf 1564843)) (node (lf 123159866687700) (lf 8560172030501967134728) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975227999) (lf 7969885242734605287460) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 8707610877302113878028) (lf 942187) (lf 942187)) (node (lf 3391797) (lf 891820483057057840) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 972891877311971408) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 94562832187416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449698375) (lf 138001863671876) (lf 7449698375) (lf 7449698375)) (node (lf 16980484269) (lf 7969732111551181389844) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 8264961094718503436332) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 7969669054559328321544) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 7305793441184017317910) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346069) (lf 105557948653632) (lf 48929945346069) (lf 48929945346069)) (node (lf 1024061) (lf 8265060184905422045248) (lf 1024061) (lf 1024061)) (node (lf 1810525) (lf 8707800026287440527368) (lf 1810525) (lf 1810525)) (node (lf 1729453183866994752) (lf 1044925282094219300) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 819750800901554310) (lf 819734300642705424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126458200121538) (lf 1130534357884059662) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876069) (lf 828739305840508940) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 3342711) (lf 1677860873) (lf 1677860873)) (node (lf 3288719377) (lf 1144009971319816216) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556881) (lf 1130537660848177232) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040960209) (lf 1044916484390125588) (lf 16040960209) (lf 16040960209))) (node (node (lf 5436219409) (lf 112155286855704) (lf 5436219409) (lf 5436219409)) (node (lf 135801968418967) (lf 8264952088618760306734) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 747672308155727880) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443580601) (lf 747687701318516772) (lf 16443580601) (lf 16443580601))) (node (node (lf 48932092846089) (lf 1135012667535679552) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 1144030862041055304) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 9003074032256896827400) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 3288637449) (lf 8264916043329066860560) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874309) (lf 1130494776001740822) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 9076734909961325903884) (lf 16443547845) (lf 16443547845)) (node (lf 3457353) (lf 9076861034940148318264) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 9002983993249698086980) (lf 1335431)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 9076536752677232869390) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167521805) (lf 3244417) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 1008911876090232856) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 7231754255613330292744) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300533) (lf 9002902902068126203924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5704458261) (lf 107213927022636) (lf 5704458261) (lf 5704458261)) (node (lf 12416639157) (lf 1008905279020531764) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 7231952413996934955016) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658419772) (lf 7305739405685070168100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 1008918473160097859) (lf 319523) (lf 319523)) (node (lf 12953551032) (lf 1130517864806744072) (lf 12953551032) (lf 12953551032)) (node (lf 106390194929471084095537232) (lf 738667307924226060) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3391789) (lf 972868787567788070) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 9076770970644182138950) (lf 11074084997)) (node (lf 1062944631225090188) (lf 9371864802941729341456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 1130534360702631992) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478765) (lf 7674521155976508391444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891648401540) (lf 918841536031588368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 1135023662652096536) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 7305577260705321746440) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 6789149499130388987926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238889312274) (lf 1008905279020490804) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 2056363) (lf 7896125297933001785398) (lf 2056363) (lf 2056363)) (node (lf 12765696389844770111562) (lf 9076680864566774104072) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 115457138711704186634616894) (lf 7969930278730879074340) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026915284114751620) (lf 1135030262339436640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 1130531059214909452) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 882782497342357516) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 1062957271447273520) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9076861048134287851600) (lf 4765048839)) (node (lf 131404458746023) (lf 1008900880973791256) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920481182422974478) (lf 1044943973456347206) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127393965) (lf 747678905225494548) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 95662008287256) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 9076473698983914684424) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 918841539252813888) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 8265096213702441074752) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 936823497874341896) (lf 794717) (lf 794717)) (node (lf 3285391) (lf 828753594659766310) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707295297670) (lf 954842291477086224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1130511268542185492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 8560172032700990390284) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 130850474541104) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362477585) (lf 918833285130780696) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 1130537661385048152) (lf 5839167571) (lf 5839167571)) (node (lf 15973843176) (lf 7231952420594004721684) (lf 15973843176) (lf 15973843176))) (node (node (lf 114908697043081) (lf 117658683621400) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 864786790799114286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7674593206973476683784) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306679992) (lf 7969741127546529169444) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12751913102) (lf 1144021520621748288) (lf 12751913102) (lf 12751913102)) (node (lf 17114325175) (lf 1144037459110920264) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 1098953084459974664) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 8781532975879558823974) (lf 3195157) (lf 3195157))) (node (node (lf 7046733833) (lf 783705504831881232) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 1130517865746268182) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 9003056020057410568204) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7674737355146901635140) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 9076689904751377694788) (lf 286725)) (node (lf 10920940896786848202760) (lf 7527082309176361648144) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99135164195684672269221896) (lf 1130538756467507222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 6051198666989325418510) (lf 7986864231) (lf 7986864231))) (node (node (lf 9664798854) (lf 3506557) (lf 9664798854) (lf 9664798854)) (node (lf 12282405043) (lf 864791188308672536) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130537662458789992) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 8707691946493453205524) (lf 1990771) (lf 1990771))) (node (node (lf 114358941221000) (lf 123151745310744) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737953558581) (lf 1008901980485648430) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 9002758780282980319240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 828752495148138532) (lf 1024123) (lf 1024123))) (node (node (lf 204817) (lf 117653516124227) (lf 204817) (lf 204817)) (node (lf 8657575999) (lf 9371954907919625748556) (lf 8657575999) (lf 8657575999)) (node (lf 15101321431) (lf 8559928838321111941132) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 9076689888258703278118) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3211609) (lf 1044942874280263748) (lf 1335443)) (node (lf 59926672416805) (lf 9371810759746200797200) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 138003205521456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 972855590743572494) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017446539126980612) (lf 774698305241579536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864341) (lf 117653516124184) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 9002641686692668473352) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 9002947938064399990804) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136283283) (lf 864786796906020910) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 8265096207105371308084) (lf 417835) (lf 417835)) (node (lf 12691760790363645214744) (lf 8707691939896383438856) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1139548161054703836) (lf 7305793448880598712356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1130537656016338952) (lf 1614019) (lf 1614019)) (node (lf 123709958095064) (lf 9002749775282748817420) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408175) (lf 1071947979370119206) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 9076861042636729712710) (lf 11074183301)) (node (lf 34637904994343) (lf 9298167898639304491024) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1130517868833275972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484331) (lf 675621316556144660) (lf 16980484331) (lf 16980484331))) (node (node (lf 96216999387275) (lf 963877532305375248) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 1135030259721961496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 9002677715489687502856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975031351) (lf 1107967979624464406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 918839882200711232) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 8707754990291166740488) (lf 1827027) (lf 1827027)) (node (lf 1148555360443547838) (lf 9076734923155465437220) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3691307015) (lf 1144037463741677664) (lf 3691307015) (lf 3691307015)) (node (lf 8412670172895966150788) (lf 137998239137806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 1062926485121531916) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 108860241657904) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134610055) (lf 3309941) (lf 9076861061328427384936) (lf 10134610055)) (node (lf 1071961176664260750) (lf 864786790262095896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 1130538759688732742) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 8560036929110215540756) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 105564055535640) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 1144008871808401452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 7231862342004387381256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896681) (lf 9076689879462610255894) (lf 16577896681) (lf 16577896681))) (node (node (lf 5972893717) (lf 963875879145463872) (lf 5972893717) (lf 5972893717)) (node (lf 4362592303) (lf 9371909865326282195008) (lf 4362592303) (lf 4362592303)) (node (lf 761933) (lf 9076770936559321677832) (lf 761933) (lf 761933)) (node (lf 3449251) (lf 1098969576328527910) (lf 3449251) (lf 3449251))) (node (node (lf 3825606695) (lf 6420241635954756255760) (lf 3825606695) (lf 3825606695)) (node (lf 48933703852103) (lf 1044916485665652756) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 8707754992490189996044) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 7674737348549831868472) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 8707800059272789360708) (lf 1106053)) (node (lf 7181017131) (lf 9297969740255699828752) (lf 7181017131) (lf 7181017131)) (node (lf 13758980235) (lf 891803993939427366) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 6789140487533087719438) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1008906378532012056) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1130538762238869612) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 7969876226739257507860) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 138551552344088) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 9371954891426951331886) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061472918) (lf 891787497708060680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 972867685371478052) (lf 2072827) (lf 2072827))) (node (node (lf 794641) (lf 138549404860488) (lf 794641) (lf 794641)) (node (lf 8657575985) (lf 1130484879457419272) (lf 8657575985) (lf 8657575985)) (node (lf 1827031) (lf 6789068428839538032652) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 9076734924254977064998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3391835) (lf 8707800060372300988486) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 1008885487811231760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 138005084799024) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 828740405352136718) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 864780748316999696) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 954875276826345496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 7305550239107557474312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 9076861015148939018260) (lf 16980549861) (lf 16980549861))) (node (node (lf 116560313360530) (lf 1008913530592428078) (lf 116560313360530) (lf 116560313360530)) (node (lf 1548459) (lf 864791188845625398) (lf 1548459) (lf 1548459)) (node (lf 14564384981) (lf 7305793433487435923464) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 9002893903664964468772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6778363941) (lf 1135023667417153620) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 7305658327697637818380) (lf 942181) (lf 942181)) (node (lf 3522863) (lf 1044936275599491120) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3228009) (lf 8560262142076933308496) (lf 1105927)) (node (lf 25841409253391) (lf 810742494416699416) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747527) (lf 1130534361507938372) (lf 7449747527) (lf 7449747527)) (node (lf 15906676941) (lf 7231862348601457147924) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745222791) (lf 1134986279256612880) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 8264925065921484406828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 7231799291609604079624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783987) (lf 8560117995003019984918) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910037) (lf 1008913531129298998) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 1135012667535720512) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 891787501600555016) (lf 2056403) (lf 2056403)) (node (lf 70927023841345) (lf 972867688056160292) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88859811120685952352403462) (lf 774698303697911824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839052807) (lf 1130517865209397262) (lf 5839052807) (lf 5839052807)) (node (lf 1990851) (lf 7674674273965792755724) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 1044953867785797680) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 963865983540641816) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 1130531063778312272) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718383) (lf 891794094777827348) (lf 17114718383) (lf 17114718383))) (node (node (lf 44533509398541) (lf 4832387096) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 8265105209906579554348) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 8707601867903835865096) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798329) (lf 936831194455736342) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410057) (lf 1008911876090257472) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 1144026463994478664) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 9076842994153359736840) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 7969822193439333613606) (lf 3178761) (lf 3178761))) (node (node (lf 7046897703) (lf 7527046280379342618640) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964745) (lf 81372451397652) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 8560226075896518934540) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 936849886153408568) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 936856483223175236) (lf 1597573)) (node (lf 11745452171) (lf 7527091316375616405520) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162635) (lf 1130531060959739942) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257831) (lf 7969732108252646506510) (lf 15638257831) (lf 15638257831))) (node (node (lf 3020005387) (lf 3539327) (lf 3020005387) (lf 3020005387)) (node (lf 31339638579237) (lf 918839882200645656) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 6051162634893771505672) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 7674737328758622568468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 7822284277342989189172) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603545) (lf 1062924286098276360) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 1098968476816900132) (lf 2072701) (lf 2072701))) (node (node (lf 6510092313) (lf 139651063988296) (lf 6510092313) (lf 6510092313)) (node (lf 106115624304824) (lf 1130504670667014152) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 666609719254876172) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 8781623047872106397734) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 936857582734803014) (lf 4630814725)) (node (lf 130303739076749) (lf 7896125277042280857616) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1130517868027969592) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 6789077440436839301140) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 79169669586960) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1144026463994478616) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 666607514862911496) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 7674584207470803320854) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 98966985834548) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 963870381587365942) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 8707745983091911983112) (lf 761931) (lf 761931)) (node (lf 69826975227967) (lf 8560181053094384680996) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125905692565637) (lf 1008923977362178134) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 936825696562053132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 9002758782482003574796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 936856480001851440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3260781) (lf 8707908152260916215888) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 918828887084204056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 1130517868967493702) (lf 7449665551) (lf 7449665551)) (node (lf 15906480301) (lf 8560027921910960783380) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 94568939094040) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 8559964864919107715080) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7674728322658879438870) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910025) (lf 107215269199936) (lf 1677910025) (lf 1677910025)) (node (lf 12953559221) (lf 9298077853035035983936) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 8781587002582412951560) (lf 6510321749) (lf 6510321749)) (node (lf 1729453183866765376) (lf 9076861023945032040484) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 1035927981531652258) (lf 864770297587499024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117661100425350) (lf 1130538755930636302) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315726437) (lf 7305793435686459179020) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 1108013059601662000) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416622097) (lf 819754091852234776) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432081) (lf 1130538760359821392) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 1071938082557001748) (lf 16040927441) (lf 16040927441))) (node (node (lf 79724190736521) (lf 112163272884248) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 7896026214343152943150) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 6789149491433807593480) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443449529) (lf 6789149506826970382372) (lf 16443449529) (lf 16443449529))) (node (node (lf 84628054252196339615170568) (lf 1135014321366990912) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114341567) (lf 1008923970718318664) (lf 17114341567) (lf 17114341567)) (node (lf 1135030266232471756) (lf 9076861008551869251592) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195149) (lf 7969876236634862157862) (lf 3195149) (lf 3195149))) (node (node (lf 7046832165) (lf 9297933711458680799248) (lf 7046832165) (lf 7046832165)) (node (lf 44535120437257) (lf 137998776008726) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 936825696897597452) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 1062950675720011832) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 9076770969544670511172) (lf 1597575)) (node (lf 26941055131661) (lf 7822284257551779889168) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 138001057775664) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 747675606690611214) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 89619861536784) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 1135012667535654936) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 7305541231908302716936) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 9076689878363098628116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29138736029701) (lf 1008900885470511148) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953526455) (lf 1144013269854912564) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 7305739390291907379208) (lf 53332287332425) (lf 53332287332425)) (node (lf 114852675792889672658288700) (lf 7674674287159932289060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1130522262853320712) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 7231862344203410636812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 8707908129171172032550) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 972886379753832518) (lf 13221568645)) (node (lf 1062952877763674252) (lf 7896161305839299887120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 1130537659237564472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429645) (lf 7969669061156398088212) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 954852740864573456) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1144030862041055256) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 7674512142180183867400) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705544077493) (lf 7305658333195195957270) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84023517546404981246148614) (lf 1008913530995081268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004373065187498) (lf 8265060179407863906358) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827037) (lf 882780302345797640) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186097745982) (lf 8560226089090658467876) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1026919682161262724) (lf 1135030259721961539) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276964839618) (lf 1130534357749841932) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876163) (lf 891789696731316236) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 107760730013744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1062963869859545168) (lf 9597689991)) (node (lf 131403384938639) (lf 1135001672419213336) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 1130531063107223622) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 6789149498030877360148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898505) (lf 98966985670680) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 9298023798844391161900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907527) (lf 675614719486377992) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577650871) (lf 8560181045397803286550) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 954868685058244672) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091061) (lf 9298113881832055013440) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 8560262102494514708488) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 882796790993518630) (lf 3293443) (lf 3293443))) (node (node (lf 3288653861) (lf 963849490866044944) (lf 3288653861) (lf 3288653861)) (node (lf 44535120453701) (lf 891794098334777364) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 8781532961585907662860) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 7305793459875714990136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681342992) (lf 963869282075574296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7718215763) (lf 1130538760896692312) (lf 7718215763) (lf 7718215763)) (node (lf 130857723298000) (lf 7305739396888977145876) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 79724123619464) (lf 117653516083224) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 8265006131814288850990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 7969741112153366380552) (lf 135804116164759) (lf 135804116164759)) (node (lf 1108019664322756792) (lf 8560036937906308562980) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14899396750) (lf 112163272884296) (lf 14899396750) (lf 14899396750)) (node (lf 1564847) (lf 1144052852273938504) (lf 1564847) (lf 1564847)) (node (lf 8523620447) (lf 6051171644292049518604) (lf 8523620447) (lf 8523620447)) (node (lf 3162391) (lf 9002893904764476096550) (lf 3162391) (lf 3162391))) (node (node (lf 3825606665) (lf 7822203192758487072784) (lf 3825606665) (lf 3825606665)) (node (lf 57730333810761) (lf 1130522263792844822) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 1044912087954685964) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 7969885260326791331908) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 891820486949388356) (lf 155655)) (node (lf 1400875) (lf 7822230214356251344912) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 891802894427799588) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 6051207674188580175886) (lf 7449927751) (lf 7449927751))) (node (node (lf 9664798852) (lf 3539325) (lf 9664798852) (lf 9664798852)) (node (lf 12148170899) (lf 100060390408216) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1130538761970434152) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 828743703887020052) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 123158389325848) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 8265060175009817395246) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 747672313524437000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 882795691481890852) (lf 1040507) (lf 1040507))) (node (node (lf 532505) (lf 117660831105096) (lf 532505) (lf 532505)) (node (lf 4362543153) (lf 9372081019704308629600) (lf 4362543153) (lf 4362543153)) (node (lf 17114603743) (lf 5534689831825006821388) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 891803994274971686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3277145) (lf 9076861041537218084932) (lf 1597587)) (node (lf 59926672416781) (lf 918813493921644560) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 138004279394352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908967) (lf 1044913185855242254) (lf 1908967) (lf 1908967))) (node (node (lf 95117487743115) (lf 878296495001272336) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 123151745351704) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 9076428662987640897544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662549) (lf 9076734914359372414996) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283269) (lf 963865983540813870) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751533025017898) (lf 8265105214304626065460) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12691792317210438467608) (lf 8781478916191355863048) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548161054703804) (lf 7674728330355460833316) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1130538755527983112) (lf 1630403) (lf 1630403)) (node (lf 123709958095056) (lf 738667313292935180) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440943) (lf 882806686598234160) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1062958372301406278) (lf 13221666949)) (node (lf 26941189316623) (lf 9371954874934276915216) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1130522266879852612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 6125057704176870785044) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956871) (lf 1008895936393117712) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 1144037459110920216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 9076464691784659927048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798732086116386390102) (lf 7231952421693516349462) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14429642887) (lf 954863182198366262) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 954868679756546112) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 8781541966586139164680) (lf 1827019) (lf 1827019)) (node (lf 1148555359906676926) (lf 936838891037130788) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6912663591) (lf 1144052852273938467) (lf 6912663591) (lf 6912663591)) (node (lf 1630279) (lf 1130504671069667342) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1098955282677366796) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 972891874627551280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3162487) (lf 9076870070726705397868) (lf 11208351879)) (node (lf 1071961176664227982) (lf 95662343831576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448785) (lf 108860242092102) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 9002758786880050085908) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 105557613084696) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 7822338316140471222316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 7305649318299359805448) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896665) (lf 891795198181949462) (lf 16577896665) (lf 16577896665))) (node (node (lf 31337759285257) (lf 963877535526600768) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 9298167925027583557696) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 972852294893371400) (lf 1024093) (lf 1024093)) (node (lf 3482023) (lf 1107976775717486630) (lf 3482023) (lf 3482023))) (node (node (lf 3288653833) (lf 6641602564839673528336) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874311) (lf 1130531059751780372) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 8781541968785162420236) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 8560181064089500958776) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8781587035567761784900) (lf 1138821)) (node (lf 11745468587) (lf 9371756716550672252944) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1130512369261789222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 7231862345302922264590) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 1135007169977434136) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 138005084897396) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 8560172037099036901396) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 139648916504600) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 7084369478396991160372) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 936823494652854280) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1044925280483147812) (lf 2089211) (lf 2089211))) (node (node (lf 794689) (lf 138546787188803) (lf 794689) (lf 794689)) (node (lf 96718788228421268288241712) (lf 1130485978969063432) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2089183) (lf 7674512144379207122956) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 936839990548758566) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 8781587036667273412678) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 1134986279256653840) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 138005219033136) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 8781623034677966864398) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 864770297789153296) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 963882476215304216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530437) (lf 5534689829625983565832) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549845) (lf 1098959681529741332) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087049461892) (lf 1135002774548742190) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 7527136373262611120182) (lf 2056381) (lf 2056381)) (node (lf 15101272279) (lf 7674728314962298044424) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 882795695508586532) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 1144030862041055299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 137998104920076) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 7674593209172499939340) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 1107986671322202160) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 8707836094666878156880) (lf 1543577607)) (node (lf 61026049777679) (lf 819749693805658136) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 1130537660042870852) (lf 5436399631) (lf 5436399631)) (node (lf 15906676909) (lf 7305649324896429572116) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 1135014318145765392) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 8781478923887937257494) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 1135007172595253302) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 1144019866924679232) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 7969930263337716285448) (lf 2056395) (lf 2056395)) (node (lf 70927023611969) (lf 8707908128071660404772) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 100617059360903) (lf 783705503086870544) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 1130531059349127182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 8560117989505461846028) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1071975465952673840) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365777) (lf 1008901980485435416) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396644407632368042000) (lf 1130533262801600592) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144045712696983726) (lf 936830091722620948) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3288473609) (lf 13086818328) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 9002749773083725561864) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577667257) (lf 9076843001849941131286) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972893705) (lf 1008913531800387648) (lf 5972893705) (lf 5972893705)) (node (lf 12953575607) (lf 963886874261880904) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1044909888931430408) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529))) (node (node (lf 7046750217) (lf 7822194185559232315408) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 137998642446356) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 8781587004781436207116) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 972878683172438072) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 8560262135479863541828) (lf 1138823)) (node (lf 15772016811) (lf 8264961079325340647440) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 1130533259983028262) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167489035) (lf 3178881) (lf 5167489035) (lf 5167489035)) (node (lf 31339638579221) (lf 954868679756480536) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 8560181044298291658772) (lf 2007157) (lf 2007157))) (node (node (lf 29138736029715) (lf 810742501865848876) (lf 29138736029715) (lf 29138736029715)) (node (lf 11511056563710617616408) (lf 8265006135112823734324) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287348809) (lf 1098953083654111240) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 1107975676205858852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6510092305) (lf 954875284275494988) (lf 6510092305) (lf 6510092305)) (node (lf 12953567420) (lf 1130511267736879112) (lf 12953567420) (lf 12953567420)) (node (lf 8657838169) (lf 675616913140924428) (lf 8657838169) (lf 8657838169)) (node (lf 3424553) (lf 9002983976757023670310) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 8560262136579375169606) (lf 9463472261)) (node (lf 846771849111306380) (lf 8265060158517142978576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 1130522266074546232) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 7231799298206673846292) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 107212047974416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916265447589) (lf 963886874261880856) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 6789068426640514777096) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443416757) (lf 7969732112650693017622) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447000599) (lf 954862087988478004) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 1008906378532159542) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 8781532959386884407304) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186634747998) (lf 9076689887159191650340) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 810742502000967812) (lf 1135024766928781398) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 1130517865075179532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 747674512547692556) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 972885277557686320) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 9076843033735778336848) (lf 2617434119)) (node (lf 131403384971431) (lf 954857684640038936) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054918) (lf 972886379418288198) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590605) (lf 9002749779680795328532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854093) (lf 107213926793240) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508519) (lf 7822284272944942678060) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 8707538817509052563464) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783927) (lf 8560172038198548529174) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410071) (lf 918839888039215168) (lf 3825410071) (lf 3825410071)) (node (lf 12953559213) (lf 9371864829330008408128) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9002947931467330224136) (lf 6510321741) (lf 6510321741)) (node (lf 1729453183732547648) (lf 1062939680603734052) (lf 1729453183732547648) (lf 1729453183732547648))) (node (node (lf 1035923583015338118) (lf 79169669234704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457193447558) (lf 137998641790996) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852597349) (lf 7674728317161321299980) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 127551939608624) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899086345) (lf 3187075) (lf 4899086345) (lf 4899086345)) (node (lf 4362477613) (lf 864790088797028376) (lf 4362477613) (lf 4362477613)) (node (lf 15101206673) (lf 138002668978256) (lf 15101206673) (lf 15101206673)) (node (lf 15906709713) (lf 1107966880112836628) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697059469) (lf 116559171977240) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 8264961095818015064110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 7231871349203642138632) (lf 135804250415255) (lf 135804250415255)) (node (lf 15638143161) (lf 7305658340891777351716) (lf 15638143161) (lf 15638143161))) (node (node (lf 172045) (lf 1144019869408149568) (lf 172045) (lf 172045)) (node (lf 12819292335) (lf 1144031961552699464) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1062924287440945160) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301))) (node (node (lf 3825508361) (lf 9371720687753653223440) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745221) (lf 1130504671606538262) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 8560262104693537964044) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 1071957874974769208) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 972885280242204740) (lf 1204363)) (node (lf 59926672416811) (lf 7896071233846752313360) (lf 59926672416811) (lf 59926672416811)) (node (lf 59929625468997) (lf 138001863180336) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781927) (lf 7969741115451901263886) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020005381) (lf 79169333690384) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412501) (lf 1144019866924613656) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 7969624018563054534664) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798484) (lf 891794098670321684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 7822338320538517733428) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 7674674271766769500168) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852675792889672121417788) (lf 7969822192339821985828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 417827) (lf 1135019264605519939) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1130531058946473992) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 7305649320498383061004) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506477) (lf 9076843010646034153510) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8707908146763358076998) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 8265096187314162008080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 138001058365496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 8559964871516177481748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154255887) (lf 954842291477438480) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 1008923970718318616) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 7969660047360073564168) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 828744798566744086) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044238889312262) (lf 1135006073083625524) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1548349) (lf 7896161326730020814902) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 7674737322161552801800) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 76974404886540) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876131) (lf 936825693676109836) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 936857579513495600) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 8707908156658962727000) (lf 10134560903)) (node (lf 855780147877691534) (lf 1144008871808172056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879004368910) (lf 1130533262130511942) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 100066497314840) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 918828887084433452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 6125057697579801018376) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 8707754997987748134934) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846103) (lf 954868679756505152) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091053) (lf 9371900858127027437632) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8707836055084459556872) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 936839987327270950) (lf 3318163) (lf 3318163))) (node (node (lf 3825524773) (lf 1008885487810838544) (lf 3825524773) (lf 3825524773)) (node (lf 48933166964805) (lf 1130512368053829652) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 882782501369053196) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 7674728341350577111096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 1008905279020367896) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 138003205849176) (lf 5704933395) (lf 5704933395)) (node (lf 15973843152) (lf 7674674278363839266836) (lf 15973843152) (lf 15973843152))) (node (node (lf 936828446616682632) (lf 117660831105048) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 8560036922513145774088) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255501242552) (lf 8707610890496253411364) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14899724438) (lf 116559171977288) (lf 14899724438) (lf 14899724438)) (node (lf 17114325167) (lf 9298113888429124780108) (lf 17114325167) (lf 17114325167)) (node (lf 778327) (lf 6124958620587021942796) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 882796795020214310) (lf 3277079) (lf 3277079))) (node (node (lf 7046897713) (lf 8264925050528321617936) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852041) (lf 1130531059885998102) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 9076861010750892507148) (lf 7986815079) (lf 7986815079)) (node (lf 3539277) (lf 8560181070686570725444) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p27130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e478e91751e7645dc77c8083007239440b587790dca45cc7a251779e763cc40d1861503b2020c17a803d00723d147938e5109a612740b58aa3154a1214262853d0a0945d61cf86eb0de23d147a18687010600ac01e80391e4e39442ef82a5094a0ed43af86a2a2e7016c26991410fce21dc41191631e8d45c63e9882882733ad478e813902a23944898c039010504e609c8ef91e3a1fae0f28f0a82733ad479881a30c2a076404180390ef21bc479d813922611de67288f1d1e860b2c1528a7882731b7428540c182ca3cea004c055073e13541e781390fd6002443687790181459e1d283c28efb21dc3be514fa2ce453a8b5c3a5008645aa8acc7ef22b21b2a8b0c4bb097a4584793516f8c56190a835c62b20d544b630983a7225945b6175833ca2d710e41e0516989f215428b3c0ef1e1545960b791638b2e149a8b0c5df1e85457636685d0a2a301448a0514f9e7a45748a88f1d229e3be40f38f0aa2bf1cc4363514f8dee3cec7a281a30c2a076486782d11d6a453c85c8f30a29f0574304914ea2bb1bb48a9515b8fa621ca421c879108616d28acc83710e1455e0d181d88ebf1d7c3f1515590ee219a8a9cf1d22a307f4785514f80a20e7c26a83cf0fce1fb443b885b0eda1dfc8a7486190c21a828a7c07b000604f28a6c2f103b1452e1ce802f076945161d29144a29300bc286514788aa384a8a2c0470785450e30a90cea2830e7c30484d3079d44fe1c0913d8b1e05fa89dd12f22731fbc278d1390c4913b627884ed0aa144e641b884e8a1b0e742ef849b0769142e28585450a1944de03790b2a26b12142845133893a0ed2895c5f3097243aa420c3a5108104e61cf83cf027244ac3f6513189aa2a92897c60909be0f3a1ecc05f01050bfe30e806307b10bf617e833105fd014e0298138a25b13d41ec43d3874e0f4a895c85b0efd0b3e03483d685970b3c19582ca8b4715a42c285a2a14b01bc85251298b6a1b1c421887910d1449e2a1853d06f61d12892c6d7097d448e2ff85d70d0e1894424887710ce1b22890c1a1008206da88fc313060e0c44542511d821604a288dc8830f3b21743ce47a18fb21e8288cc20904a9445e2fb81bea22b12d42a85109865241ce2c4818083b70de41be81da9c471fdc43f88029b070954383907281c303848848d8301d2388a889c66f0cf9421e84385508b57187c0ed45a98b5614f42d45111912a1f4619387d90fa1443e170910d911e1efe43a87bea21708e4120821101690e6e0c6839aa213037c06a8dbea20f022c05a4487890e1a52882c87910c1038607080eb01e63602881c3710721440600d85d0a1ff0e7c02d83ce90c7216c43150fd850a0cf287dc047025543e60d1861b0ba143de08884ed092143d60808084a1e7186c03081d68f5f21b43d750f188020f9c5cc50ef841e097a876c881102721d440950eb874a00f41e150e98ba21c443488550a1cf0d941c743b3873a0eca872c8770fcd1c6e382871aa1c7017c03f4e3582c205540b68e348d1f1c4434750e1873a17641f983b28d1f1a3c2a846bb8d761ca286fc10b025543762048557084902ee2c783810e8d02de05b800f01751ae61ba870f0d9a1d12355c6b90d56174229ac3510c7e1c7a215c5870e55109e213853508551cb638685710d5e1cb2395c70f06ea1d1a1cdc18503162a6a099c5730e5504b6096801102650e660d0803b0bea0af40de408787360ca41cc4085810e003404250db80be021286cc047077d1236246802700321424283861d07ad435e318840e87b701b41ed50d58e1e1b343a285450d29434e44488388f0721d43c143db874e140c30e83daa1a317a41de50cf83460bbc0ec44bf86f61d0a259c4b3097e1542866c61503b1432e146833ca19315bc22150c7874e184c1ec50c5850a0be2413c047025d1d6e3ad88270a49430e085814a8f8b216c3e243d5874e0f52432c4850aa1048e2f7843707790006003800102451d7e3af8864a18317dc02483c08ef720dc3f1412382461dec29243d589ea0f5285fc61321711e4624e8aa28ec71d8c3c850bd90b6209a85dc3a707a942e61d383d6a16f18643108260a1670e9c8595077865a0992403d077100d42d6400887a8e931c3c0ed861b0c3e1d22859c62107ad42c630f81d8a15f083c13250ad874e0f6a855c3a70c420f6a84cc1a30c42076a3bbc86d0eed214e1ac83969003222c40047b990da214a3bdd0990ef51dae3b587b8913721b444d50a98e1a1caa853c8790fb9429631081d89033222c40c47678ece201a3cdc87f0f35208641f88208ecb1d9440e50a3904220fc3e150a18f7e21d4402509f86ae422284ec52521371f7484cc8791049425e3da88750f1141ae2da906b0fb51d0e3878742a12b1ed443a8880a127083c130509186ae0e42847c0cb02160334014508d86020cdc134508b834a069c19e5089841e08f283cc70520f141ee1b1907a8f0f21fc3c35087822205fa3d9c87f0f6542161d483ab0aa1420e23d84e4a1030a14107835b067941fe0c3818b13ad41f612a832505c141ee14082e0a0f3159c38e48418be60f0a3ebc76b0fad1eb63b587ac8eb31d6442085b4a0e741cc39e507790ba224283ac25520e722443d4c85d0f511e8e44587a2a0e3042c014506f890a131a43ec87f10f922264458888a0db0d541c8506b90ee21023b4c7690f19) (q (ReplayFast.packedGroup 6 0x18d638986348e531c3439447278e1a1c9a392c70d0e490a460d3829089230eac24841b7834206da709c35320f10f061d283c0877b0e941de484f80d642c23f3c06b228502ee38780ba87af01bc84c40c1874a430202dc4350781000e00183d70fce017c4278f310182015402d8e131df2068c75a8f0b03fe394275ac3d721b61f9a728cf1d05de03240e94871890a1412430c0c30051213e8bb8ef90fce4294899468d8d1a1b8a120c5d909e2213a11dc23b065a09023f3ceb50fce45e41eb806100b242cc79847e7a2f20f5c3f380c08a1b143484d852883b314ec19381d91065213e01991148fdf018c3f5c61921711f9e03190b285ff0e9c27982fe8f9f17bc8b540c181823c2a3cac377210103068b980031e620f5c77c806122b203023c6c78d064e076641f87ce81833be4060917b1ca1041e03081a321e6186c12b825b229d030677c810700063cc430087e703b21fbc41b884f0182000c3ca862483b30f5c3c08f4500c2068c0018f310c020e7c1e7912f099e3ad417781d903a6186c8a38f408fcf041c0b18f1c8f2b0f5c00185d70bb23d0c8958f268f03018479e46c78fa61e52083d177020d16b629f8504820f0f5c77c806100063cc40838f3b07d618048998f3d1e8a134c8a087ef106e213c438862507ae018479e8f450b5a1b2c16886c687870df40c0410787863cc41eb87eb00060f8479384bb21d617bc8be8eb51e7e44ac7a187e70c0245ec77c91711e3a1bbc7a38f450e2e137c16d86870f021b2c0838869104e21e41498860a2e3000c8bd9170a2fb00e486f517b87ae45d601c9168a29f076489dc2e906791fae1eb803922763be43f58f1d229e0f6475a513b8fce0f5c0018601073e01848998f3d22ea3d1489d8eb48fcf0f5c00185d30bb21f9a1e1c3c322f33be48bbcf0b22e707a400147818d0e137c16d8780a29f000c300839f0dde1bd47a28f430d0e137c8a7912e8fc700f41ec44f189e21f8a3bfc14b003e033a1e1d1331ca2000c798860107ae018479e8f4522e63cec1f584d322821fbc3f6883710b6213c438877f0d8e0b4417783c31d691b1e1eb80611e7a3d140d1800303b2186c7a08f470e6218942d686c6a2e70f5c0308f31000645cc8acc3e122b145ce8998f3107ae018479e8f45000618041cf91751d6a45cc897517587ae01840d180030c020e7c17781d303b2186c7a09147099e0f3c8b9c7ef106e213c37a8f430bae18928a3c3d70296004403e80c9228d456e04780ce8f0304f4365915b0f0145c60f68ef8a2d3018404151658afe102440ec53b103a13928b1c07d001e033a858c1a305ea42c2899cf1d000607fc7854f3d83463cf2408c87f102144561ce85d9226533a61cf8ce88d1f1a3c2a88111092142ae03790aa8983130488a43b5873a0ed22d5c06b03460bd42d543d787ae3c2a852c1a3214933a626a83ce87af0f5c674514d8a76207640e8875105d429617790a49e7b187c8a643d78402000e0018f0a878704240a9813c80070f0c79e80030c260e9c0f383d719d1458627f9168a2a71e542da87d3108d44b6036912c896312c42a843c39e7a000c30983a707863be2433c6130f270e9c1ebc06307ad0f0e03783d680073cf47988867009a000c674805f00c2017475a8ef91c26066c30683c31e3a1bdc37686f31e763d147a184d505b61a1c365886f10b61e4c0e682471e150f0e433800319d201843f58ef88007219c006801d1e62000c79e83ed07c63cec79386f70dd61bc42f484cd07863c747a28f431ca20b2c2968167054a07ac53e8ef909be01ac75a485190f22142433cf3100063cf443386f722a5219e79888670006454e79d83df1e4e0fb48a28ce890cf3c74798915319d23c2c79e81e51df2185479e86eb1e8a1bc47a186870346076489882d11ca20a94433887722b33c9c8a2c03d010521de2ef84a50d45219e79e86f11e86000c3758f450d0e182442f887710ce0f2436547c7844e1774210916e899b17a4266460b8b0e169a266c4bb228904e644587c7064d000e79e8139009a000c037806d00c63be475a8ce9099a1bdc37686f31e763d147a1815d05b6182c26b86870d9621cc3e98781027d1336031806f1df233a40f58f1c800704e40268f3d1e62000c266805f00c23ad477c860d0dee1bb43798f3b1e8a3d0c26a91410d0e453e16d915880130564004482986ea0e5a06cc0d914cd1f9e8b090eb1e4d133679e813900063cc467486f70dda3cec7a38f4522a2134c3f38877104645920b9c35b059903661be817a80073cc41cf804d1e3a000c02f80611d6a3be416a860d02e63cec0af80d882e73be478e8eb505aa1bac26640d989aa0f3c3f6885b0efe04fa001cf1d19d245cc78e8ce91e62453c026806b00ce3ad470980d90005014e3e9878080073cc479d84d519d205cc7a388290006014c2cb878122e2149a414c4d502e601ec3b987d31052458a8a7cf1d229e01ac8b9c1eb1df1453e78e839f009a3ad437586f11e8a3d0c30484df05b244bc3439158a19b0dcc0bd47dd807201fa09ccf3d217e04e23bcc1a32149133617e8157150d04e68a78ce91e7a3cc409c86f70dda1bcc79d8f451e86134c34384cd1d6a450c77c805b22821fa443c87dd010600ac01e850d1e4d1336304839f00b244bc3f7883710e21b2c16882db1df2068c86644c9899214fc26641399e62) (ReplayFast.packedGroup 6 0x4452084cfd9001235d40fe81f31fe63d5402490270dee0fe4831402ba2b24194015800d001235d47ec81e703fa07cc0728fa31fe63d5430a87e7008a455c7788ead05a2013c0a7810900f61db43be813d099e431c82284d50dee418a8acc00922b235d28b5c62103ad45661008fd8a0cf00246ba9067222b3d540f98fd8a0cf00246ba90671f4643760f38fd8a0cf419c0048d75191a3f64100906521b201bc033904508aa38c2119c2b70465002686e8037001244547f98fd922b2020a86ec009222a3fcc7ec90dd22b301847d181e90dee419286ecdff226243728a3c03b07b144567ec911503ca3e8a88acfd9228e44528a8c813105d453e2fa81bca28f3f64646914503e23d5288bc28506ee0bea570c5b721710026004806315c23d5487bc03b010542661ad9088801300248328ae11eaa00ec7ec916921ed00268228ae11eaa0214831800907be0f94813905b08ea0302004cc8d15c23d548a28fa3007617ac0de80851fb2002471880f5213237fc57091171ea900268228c8d15c23d548a28fa30c1a00ec04280d120c63f64123800907b23bc28a2c03b00c243628a1c5eb0375445e15d90dca13307947f94ae1810a426407c905b01ea06a411d8fd91bfe088c8a18ae1222d450e02e91338fd642fc33e50999fb2426488bd1171de14266718913320b6113c822806308a24262570c13520c6411428584d507ca2b82899c135035202148318fd901f637fc11d822302b2294c0be90790b1a296c28b8a58a25f12741da511783ea07740f890651f461f9c7f9511583fe4192119c233036d43de0f48fa2a1eb017404050f389aa0f941e750e1807608ea86ec1771d59436630a85eb21af455c0eb81bd0f2a06ea868c5f703794306199823c8e73444439c50b38bee06ea858cce909aa1d6e3ad87eca13700ec0db50998fd6419a848c063010141ee22790449e8300f404044478f7a0b82220c4410a82111a430c10b10c1211612e8844896f0de417d44b1896e12c2703c5d91c0d33a602c8ce89e7f08c477bc79d0f913ace30f81d69c370a342434e19842e174270bc373072d38560f48f489c2312740a985248a4f450426985269c1f15b43924e0d8baa44e2704c5d50c49381e278883c85d70bac0a54aa59096189243fc38110df163c0c040d9a0f6036242dc125022520f6018886e81b320f442d887f1e3603647088e07212238347048aa49c1b137c3768e1a9c13056437b8e1481b3036422780029c0b177c1da40d990b620f443f8f1b1dee3acc7a080d902b21bdc799487f9e7e382470b81e91c1521e63778f1681b303640bd81c306f22a1a41fcf0d09ae3c5a41ec83f107a000c43c86f7107e000c41e885b1c0e21e478d8e0f099a38148958e191c2238341658151054a0f2453e487990fe21e4846c063228920fe41f907b80c2020c01b90f49e8f0ca4180483f9e7e20f437b883e9d6f00f443ac5e9078120fe7a2908c907b000c41f883d10ea385478d83e51c2120fe41f886d807a45a241ec86d0006216c7a2883d1d6e113c0018f331e8e056437685a920f62afa436c0031e8a21b2848ce0d1c160794704508d8006113c7a045278fda42f42934f3f9e8a000c2278f3ea10301840404f218516044a423c8471e423bd40f48f04a0f7135426b8f369dfb20343ef483f907e018c8638efd1e520fcc7a450798b1205f27a3c5951e653d1603190ba9e37018c863486d9e3621b47a04f1f8b1e060a78dcf1b07ca3c7a75bceb707ca3aca7a1c37721193d0677b8f1b03ca3c22707ce1107ba383a79fcf351dee07a4784485b9e7e000c1ec80370072216a79fc05f21753bf61fe83f11e55222e30c90ac90ff385c1f38e1090f3385c1f98e0e90eb38541fe8e1690df106c870486d87ca3c340f28efa90bb0de4839485b90b6113c70281771af9216e6cf81771c9d20f641e8f3307ce3d22423c8471e1e079477e484783da07fc77948458c36075a41fc83f1e660f74794483f87e20f94792483d87fa0f9479a468fa10a1a3a3a4c1a30e9120de389855080b70e9402d4835873e44ba29ac7050a691aee38686ba8e43119486e41af8e0a1c820ccc199035d0ec61ce83b0876f0e741db47d9860a41ea0e6c19b03990f3e1cf83ce8e731c1c39c473f8e0e1cfa39dc7070e751cde38387368e3b1c1438e471f8e0a1c7a39ec7070e791e3e3ec878e8f9b20fc3e64809907e20f23fec83f10111f4e41f87fc8ec31f4c3b047738fa61dca005c83700151fee42e87fa8fe721743f947b590ea1ed23cbc8750f2d1f2e43f87ca8ebb21fc3ae47f790fe1fda415c88b10551eee44587ba9067216c437480d90da20323bac8790ee916d642385b4906321142da453b906a14ea417c82f0a7520b6418853a905720ac29d47cd906614ea3e5c82d0a750c9e3e583268f931f34193475d8f920c9a005c75d00151d863b0800a9e7b18641e945a38a56168a79dc3ed22a10b3e1d382ce83b7068c0ed4f318342445a793c1a321e5121e38884869e3b0eac87b4f0b8752435a099c70d02653be61d290d89d6b0dc484843d580da0f52091c3a5024539461d290d08d2b1c4434a4219834a08623a0c70f0e811d1638787448e8f1c3c3a341d78346075a0eac1a303a9103e1d4840e837f06840df41bd834206f20dcc1a1037106ee0d081ba83a7068c0e943bf874a0efa1e2c3a50789))) (q (q (ReplayFast.packedGroup 6 0x47b2119c041046520d602c8834a5630dcc83950b3809242ca919c35924653cc60248f30a33f16048cf52af8da21b6c32352ad8b0e0dec3a252ab8ad611c42d052a98cda02ea953c38103014a962c485a6a547144484152a18b1e0e043a2453b8812157429d529f8d621c9a94ec3330652195411e41338cb604ca1bfc37f0cda1d0a8aec4d90f953c7e369915c886f0e042c780bb0e8a19a48ae442f87023c7a172c42f086e1542171c2e506460b8a94dc1db02fd493e2bf847b249e138a94cc5d909e2452294bc47521014a5602f90c29c63018430f8e30a527003485c5101803a44023c8c1690f214a46090811b13a14a3e2ec83b290ef0104947475f8ebe21da947c5f1046a06ea946c12b05994a2e37b82c8a4f317cc93c528981f64a1e01b8080a50b01ac17781d2a507159c1a9871ea2d701bc8b552818daa1412937c5ef007a49ba922c11f248949fe51380a313d549f63528694a4f743942679274a4f312e41de5277808e447293ac051079d49ce31690f8a4e317bc937c433078149b63988b6ca4d7170432e4adf93d6026c56f40d78112035c05252618c3649840eb526990ae1dec1d9526789e60bea932c1dd00051aee2b8835d0d751d6e269875b2281498e15e81b8a4c319ac85c46478c8e19342e8525f8b1a1b740a48508a4bb050c0a38028a4b715f4383855b0f95496610a8264a4af0e941d4843ca4ab155c90652538c9619142e8525186f216340a4817e96cb15e42be8b64a49f116440fc767103d49361bc814502f5492e3288444a4930634456500ba01635441f1902aa48f0f741fa8d1ca48b157c34e81af21da4842317c62f081d48fe29791d0a42311ec28a84aaa303158c8c092109e9f0d0c136923e9dff33b47a781ef1dfd490e1bf82678daa162c3a2426384ce0ccc13145358aae472c29a524184d648fe104822ea47b194421e523b88f620aa91cc66d06fe1d1a91bc56d0c1548d6103918ca46715b485450758cc641d439f523186e209820eac61f03a948be34e82aca3b70d642b691db0e5148b61ac90a8a457019c0e95229814608ba903d2071101489e3da82aa8f5b09543d6845c910f0d3c8cd869d0f1e221c9085225a21a1cfa911c1390f3208b2910c31f0729487e03581d2a43b17c40dc521b8dae1d12128c1c304a14866181808685370a6c0bc51918ad2464290bc651026548561ac8828a42715c41ac91a8a42318fc2b181aea41f158c29a51eb8d3a47aa906c4090851482e2c3920988ee169a903c8130955481600588308c93193c32485d0a40711cc8c25201869a1a7438e51ff878e14128fec0ab23f947a61af91e8a3fb029c01451fb850a0b228fcc547088547de3b58816a3eb428c17051f386be15b439451f1a312108a39dc2e1221a1cea8f7c409084547b62c385a4a3d70d3484a871ca3d315b48e651e78c3607528f2c80108b9478e0f08f62a3c3205c3b582b0a3bf1e3c40b51dd846e17c40de51db86ea161c1ca86e90e89476631b871ea3af0d5c8d251d5890a141a8e9c1c305bd474623b85a8a39f102422e51cd8ca642a28e5c8851012166a8e4c655238f02bc11e47c98502070c3e491c58f52094a8d3c7070d8a0a048d351c386de0c741ca51c186b246928cac37d232946fe30e83d2a37b160c2048806a377198c39e51b5a36a115a84ad0950559201e39e880708b946e61668337047146de1d680c1084a024c11d51b5900e1cfa8d9c31f010d46c63e98892a35f1ac439451ad8f9a224a8d5c5850a5e16928d4c6af0e51469e888873ea34b0dc41cb51a38792139a8d0c58307921b14289847b09c1467e362873a853f0a7c0bc519d850204e28c8c5852321466e1a4855d014646660908178a32f14c48c95195819241ca8c9c5690b49464629585a4a31f0324132518d83820982405c61503a91eb63d6880aa317208444951898fa622128c3c5f5037146162078550a30718fc29a80a32303220c3fd8428a2ff0bbc0bf517d82ee3a32836c36f063241b28bdc045036d45de18e8086a2b317ac0dc50dd837206dc2db800d03ad433e03690ba8a53127429490bd00661f84897509d82d61274019909d076941ee2f5803b037541c6032907083b311ec0ec506984320cf2832c58d02fd416e12a87a90f9141162c387449f4701a43f54e05894a38126bac45d04af1d9c416402b8bee016a004c257005621140048fa2908b019c4224009801243746ba502782721e641174fd98bee45da12bcfd904ae3e8c00481e71ae93fce02290449eab16340c040ff808203fa718c5f70092435a6ffc06b219d323602285f5058606f2319c81b09c1140602183be85d31404856425b8bee01241e24257801235d47188fd90056186c31990650cea416c834917b1fe641ec0eb866d04ae07cc7aa4257991a00ac30d915705d2075c12d8257067a416c0048d751c623f6406d85eb21b2456415b8041204e11040dc8dff01fe0d5c1af841b147628e43a68a1aa0f701bc83d517b801207f46ba4633801208046ba42198c6608628bcc10b057604ba8bbc04922cd13be27784eb0aa145ce25d8ef8a2e317a402d51598092436202dc04300b5445623d90678852418e3fd882ca08b17ac778c2bb03793ab603790be8efb01b485f45e38bc60eca3b6c613059d04f6205863482130a1417d402b801235d4833915920ca04240158dff0082) (ReplayFast.packedGroup 6 0x38b282dc18b12d5086600782188d270dd49c846598cb20a8635687268523043c349829084570a041a5820906d2095482d87a50f4e14dc3c3879b0f7e05e411582a105c104ee1b586c5027644348e95199869615848cc53af8ae2130a972c88d08f61f2a2f6c5ed0d7d0a5e2c692e4852b0a5414b8178a75b1a5c39253ab83de3da29d4c36b02754da68c3921d22423cc48bd9368a6ff06ac9bf53a7803204ba1a0c35923850ab61a082aca74b0d1c38f5095a12a4e6a9d1c6c10df14e86367848b0a0943a630e90e8a5c7151c971539f823e48424e0c5b7138102fe104826f017d4e7610483490eb94e6e1a681aea7330c24156429d8f361d7414e822ca72f0a04813413386be04ca9cac35f06794e2600f8019019d4b0e18482e0a33b0da48ce5225851a0be2155c2810555123e24786948d670dac91282e68d1b1a3438044c5898a131c35983c0827f0c24154413b8b024b0a003c13f000e04ea4e0c5b90cdd26ee4e089baa35315c48d44325864a09fc9c4539386e64e461ab8396a44f1944392520d8ff6087c9064327a44e0c9a879c3a507524dac87946578ae6195c9c7c6ad0e494e3630985d0a7170cac17d534f8d5e1c9277bc379269d0a5e15082971dee08aa14ac349052909663da8326811b0964046518d8cbe463214ac7850f1604e43ce8294a7130be40e08252852b0c9414a822aa21f0dac362910f233d4df611b85f126f94e1e145833ca70b17ac0de5383851a4e063538486a6ff372c8908f18a6fb00ec0de522f824248ba9bdc567024247aa868c04921a11e263c487b505514de600c8128a6ef0c447d853758022006403e53738d6617428a7c041229d4dc60108013016920de41b9100a4430d74910422f868608ba9b7c00d02554b7686f92dca6db0b2402282c6a6d7008c00a80b2a6d315bc222854b09954d9e01e8440a6cb4b7401d82c4a61f4c3c598830f15354d8e0f68d06a6c32e9438b8ba0a6bf113c716535d8a362d829adc74d15e14d661e48fbe938325ac3a689c0a23706940d182608e37446c38d52dd858a4b740dd4231a23608c2961c6c50e7d1aa614286b50d524b0a9abc145028200a29aad35300d6097a96cc71125b14d4e132825f0c36455a98cc35d235d21962b7886484330034067408d811a086290dc37926310dee1bd921aa5bb0b142fa82c88f5b0de417c40bf86da02fc331858308ce10243d652c7850a4b1a902c2c70be24b7283ac58320e9072e0a493308393072c0e49204a6a314b4837534f8b1a05240c1534d86d20db45a1534b83f23d8a9a4c5ed0bce19e29a3c6690e854d0e2a685430989478e9a18f0f23c6344a9a1d34303de07ec77948078b06201a9a2cd191ed2078478c534399c2078c679532586b606c499253418b1a051c0c1533f802e074a99ec1fd0402079c7b7533b83ca33da144c48b0d9e1aa414453398d8a04dc66d53379ade07d4678533587c234fa999cd071a3207a46b75331850a0bda715cd1900ba38aa997c17f00ca060260ec2d3172a07fc5cf42d3972630741018c26849b0b4c1265309a612341a069c0d31ba50ad615a833c8e731eec3c2424d86d20b5c1268738a65b01748b141f79ee2341c0fb8f02a657070c1878cf4a653017c0a553278f7e0b8a992c037046d479e8f381d50e854c8e0308eb2a64301848ab531f89363f8a98ec2bb046d4ae632792b8a6370c5448350838a2a420a98cc6dd02920bea20ec563083a1c7a98bc00d03a54c560ea83d703a601ac285530999e2078c6b74795850a4be43ca871126114c4e09b86c505c54c460a3817ca61f0c541858a8c8e93163c1c08748a0fb163c05d92a102fe060432f86c1026a02f483e530d868e1c72985c35d242d4c26142879506ee1c4c96140d381a634aa983c653253d4c1632a823a886f02ec3328436a6070ccc11f51bb8b0646ea980c46d075e109a97fc4090792493a97ec30b1291476643e91d8a3f314f48fc52fb8e26084c19e52f986b606cc35a82c690df0e0405e886ea5ef18dc0d752e188d60f2422c50c981264322066c0cd25c14bd63ce878aa5e706c488352f18d0e1d7a977c18101164b4a976c06b03ad4bae04692d2a5d31b5c95052cb8ac618fc96552e788f614ea972d25d02fd4b8e20692d28e931d24033886e8eff4a8436b877e9c330cdc1968e18a5c3032c01452df82fe421c0a5428985121a523afc75f1c094b7616382c9008a06ea3e9c30b1f611b86137820906a2158c31f809d257a1e7c3e9920c8dbf1b8436f52db84c24b6c1324e19a116386419e52db80ce455a96cc28906794b0696082cca5af0cf484592d584261742969c17f0302019406743c580860f123bfc58f07024a840bf81810daa01943bf52d1803e052a967c06103a50ace159833ca59b163c3a046df8dbe1742965c09d241b119c90652bd8c7e4af2964c65f01754b1e1bc833ca58b084c31a52c38ba24afc0e882f8a5830cdc11f52bf8da21b6c2e852bd813a08ba95dc7d30f3d12de14284b6a5730d6c0d992b7841e08e2951c6670cd6174294cc40325311e461fc8790a4ab15e4951524b8bfa3822922c34d248944be2329254a1e715cc925405980b243ca019c033225d0bae08782eaa33f0dac8cf529f86ba4a7a95ac0632511178e01a85e2a4c717d493152018abe48028a4c3f9229138160198e0485d3186417452b38ada)) (q (ReplayFast.packedGroup 6 0x16e63f81e503e23e6c8a28f4c80b33c7c9c290990cdd00d61f2803518ee00b402d80031c6201647c7405b83e23f2a02cc1e51f9500d631483c100e200b494b867508ea3d0487a80351f4a1154710403583ca38ac22a8fda805b18a437686eb1fde00d401680590782016c69588671fd20f947f6867508ea3fdc87a93f480b70fb47f48ead1f62079c7b840599fde003401e8d2b07da42fc7f4402d8dda00d40168d2b10ce3fa475b803d01060174716808508ea113c7f6404f81a20212016c6eb0dda3fbc2ca8ed102ba013c02c8dd3005a016c03d80e51f61016e37586ed1fde1654768805b1fd213540ae80350dca3fe43148771217a16cc29240598dda016c7f4803522e23fb49af86ed006a45c47f686eb1fde1654768805b1fd213543728ff90c5216cc2d7882321ca143402c8f710c0e21147fb405b8dda00d4308805b011245c47f680dd059e38b2044c0710eda034a02dc6ed006a1bac37285951fde3b440ae860d10ea1044027862905ca3fb402d92710eda374c7fa8e2d005a022403d876f0eea02941138fb085cb1bac30886e50dda18a401a85951fde3b440ae860d10ea118436e9167187e0b9421890ff09810b9601a86290dd61b9437685951fde3b440ae860d22ce184443a86dd096a15bc61f8e8705ca43fe27f83d29d0f18a43088443237e42fc20586cf22011b767f78ed102ba18348b3856f26a20f4a306cff9008e01241658e871e460a9c53c45b38926127c8b380471d0d1656376884f1ee21bb40f38fb0806b1bb401a8d2b1f6203bc2ca45af82ba135429245958dda3ec47f186eb1fde1b947fc80351a5645243f28773005e4f940f38f710b5e013c2ca45af80f605742cac84f1da100d63768fb10dda1bac7f792691fda165401a450d8c1a43fa01ac6e50dda1bac7f7931f1ff23f8c2ef93e524d23fb401a8dd308360ec43ef880d01da11ba01ac6ed24d23fb49f286e51fc61bac7f780370b5e3fd47fc88771e4600d40ee8f71109e3b442ca81590a1916be37692691fda4f943728ff91fc6177c3758fef263e10641d887df0fc21ee443192b50c8616cc35182930b5e4e1479145af8dca1bb43758fef263e3fe47f185df27ca49a47f6841907621f7c3dc92b50c8616bc3ed90e50c2207747b8884f26423b4436e805927d54ad610d822520f63c8a934d3e50dda1b947fc8fe30bbe19dc33a8ff51fee49a46e980fb256949a6210803124d21f1a95ac037256a43d47f493f588aa38b29f2c6ed1fc61bac7f7861127c94fce80a83df20694fc61e48d40833300d40cc53ef870205fa9f6cb7d253e2c729f5cf1b1fd14fa62b591eca7cf1e1c0bc531fa63e3fe29f2c3df07f234ac3c98fe8a7c715a426153e19f0e0f7c7bf4f299a360f7c68e4cf799f20f7c67b4ce599ca0f7c673477b87c63ca21dbc77b076d4f7e85586dd0ef1143624d850c9f2f3e6c38b8f96a6df00649b7501ba036407c38b9018a7b7357c6b387171ac54f0679c83df1e5d4ade1ac8726852f0dcc14b506f8ad214ac83752078ca24d3a8ddc359242d469e30983d29f170d7c32892b69d87480434e92069c5f4f6c1fd83ef1f6519661af8658891f0db48dd428f851e123a174c06d05d11f261b487c89c4b0dac8d3486180ca218270fc1f503ba3e2a4d3d3bf2781261e36e8504848f091c70f8e2f04923892123c2471d863d824c1c51d130e14444c1451d8a2e14744d3533b9a1e07847af4f6ba6763dac0f38d1aa67707f499d53cb9f6a343c1f18fbe945712e4164462180da42b221cc6210ba10f1621c83c493af4f2c4eb851914554f7668d83e11a394f6e7dc83e31f854f667f083e31fcd17e635a81b30bf14f5e80b93d39a624f4c6ae53c7a78e35740f48cfca7ab01b40be53d19a26342c1f08d0c8a97152c2a084c6821b04340954cfb83ba07cc67d53cd83424f52979c35b04724bcc11e42b3a3c60acc6138b93183b07bc60442d3983a0b4a9e5c52327994cf603393ca850f12241434c1d983a07f41008c3895974cf45655017a7a2405c1f19036a7ab069411c53d387c235029e8c3ef07f63ff29e7c5f10cb94f3628b89dca79748ac7598108a79303041de8ef90be60b2a9e3c1e704023e429e2c5e922cd28965ab809b14494f0e9e18a970a322d629e1c51f0a222a627b1c0491ec54f067868f6103c2344299ed33d278207a40ff8cf4a7834cf467f81e51a454efe9df8cfd03ba33aa9dfc1f303ce3bea9dec5ab0a09216e1e080130ba102b60568028850f0a1c42d53bb8b7e172c32e526b8b6e49aa96bc35b25ad4ee605c8104a09b40a482683ef1a9d46e61ad91b8a6e717bc1de43c58bde0f12960c0631f9f00ec04042b7807643d2159c2b705653d267a48fcf03c607ec67e4fcf99d607bc77d4f499e9235740f08f909f2b16440c7839b031227527b1c35b0086011c9604acb95963d6c7b1820319e52b2e5658d1303da3422565c1ef03d63eb24f2c5c30921092e4f29373159609e44fc42478496091c7ca49e584f62792761c24f1f9d39c67618d11029e39c24f2c27104ee27929dbc57909c14b4600b92d0a30318fc1a89180a6e709cc13589e88d4f1a9c9b9534f8ae24d3a9d9c26b27654ed63cd822ca767082412953b1a16648748908440a3a70a049ce429185220cf2834c01f051641a2886c38125d20bce133814a85230bcc14840d381a6) (ReplayFast.packedGroup 6 0x215e31c8005108521567ec84bb145520de0229178904b0f8470247c78bb20fec8a5404980920cec19787c68a4b1c4c387852490471c4c19d83350e1e18647d1825f0cdd1f1e015927104791dd63898711074e4e323b8c421076513ce27986e28dbb31e41f78b9c8d1b314c1f18ba88d0b2e9c63283e318a118365c88c0f07c6302a303c607173a31641f18c468c0f181c5cb83ed1885181e1ef83f9173116ce36c85048b5703e40c045958a920cd40bf454b8a920cd40c045258c3219ba286c7130e2206841d285f70ba10f3e3008603181d097662e8c4907c62e7a0edc5d90bae313a06dc3590e51015623884770cea02dc06d8055010a328202ac0db08ee11c405b867300aa076c12e83cf19223e8c64e83e1193603040fa8c94879f328c65483cf193a0f841f58c9b193e03042cf9279192a3294392822501be18321e7d1370a19097612e81db01b611dc23880b700aa4ac42928a1904ee27aa12ec0db08ee11c405b81db00aa0f3c0f48c9704ba14944fd43cf81b611dc23880b70ce6076c65180550a4a27ac513826d0b65076e23b8471016e036c02a81db079e02dc0f481f5056e36621e7c1db08ee11c405b80db00aa19cc1e787ef0a9603040fa81e91b31152e2a583e103d236aa1e7c47708e202dc1e786848a9707a46d643cf879e07a46bf43cf88ee11c40f4854b1b6d076e3f7847708e202dc06d80550ce61b741e781db03ea35f46d18da70a970e3406f860683b7152c1f081da8a970f3c0fa8d9e879f01847e741dba10200ec01e81f51b390156339847708e232646e285d50fde36f42a58da900c201541f08f411b7501563f78dbd08ee11c433a86731b8a17542a58da90dba360402a861b00c216541e78dc10b3a076c0c043cf8c3618042878625109243941e79141099e37242d5878105ea19b434646dd80c209748b145958c02365c36e861b0b3a4a6a2a5c5950fde36f4301854b00fe00ec0f18d9a8a97017c02e8d970a961b766e08643a27233a22cac7ef1b7a2ebc1f083eb1b76370401e859d0b3e02041df8017095e3c2c2a840db88ee11c405b867501b616546e181ef1b511656100847108ee19cc33a80b70c8616546fc8dfd01de0e34303459587de1652321c47708e202dc33a86730dba190c30c87eb07a6005c00685851e161dd45dd87c71bee0fe43b88dda8f8f167c277477587f6100c3ba859f0a560efc5d884ee8eeb16146ec8bb90ee30efc1e084c10edf17cc83746439bc6190c2018de08dbb036c23b8471016e19d433980ef13d6289c36e863f145e48cc13b8a188dbb37e4342c1e91b65036e23b8471016e19d4339913701b5190e6f28deb08ee11c42cf80ef071a181c1fd8dd5018249e46cf8de90e4a0894306c71713e9181e4f58a270b67286431f9233145d16566fc8dfd07c60fb46ed8df724f203042cf8dfb1b421c9438b822501de27d206dc61b108a16546fe8df91b0a370c6f180db03e607f46d08dcf0182498c6ed8dfb07c61c5c7078a2e8b2b07ec10082031b72366c6de92631bfe03043008dc71b764a646e0854b8b3a05f2292c0d108e202dc64c80df192219d465088450a1b07a464b44ff863e440a27cc4d30c121b2a25ac2a50ebd10c61be817f211e0602205c4750caa19fa1dbc35d0ada46ba172c3750e89085e2c4837302fd07de15e914e81bb42c426a85b10a4a1a8c882882481a7017c898405b80b6102c6a6408989fe46fa01ac6290dca18443758035002a00340098089008e00f406e93df03ae455c06992bf0cee19d410b813d0c6a152c72840dd805a00d4044803d0dda012405240d381a6037481e83e920a503761f683ff2069034e6b38d5b07ca3532052c1f703d6077c6784089806a00b43758089007602949ef80d303e20b92052c035011200ec375800d005a037405280d285cb3f447e283df1f79037630890b88113184401a800d0dd6016c06e90b9081500d631486110dd600d417286e5005a022437680dd08164f7c1db8f6b1f790ede1fc83b71f35102e80383f920790b9637586110dca18a4016803501120b946b3903d1d5a07ac7cd43b783ce3f42172c6290dd61844372802d006a022406e83ff0c52459c1e0856f005a0b9421683b703fa3f121dbc6290c2246fc85f86cf09f213fc41b42e583fa3f2a06ecd4d1d5a341c01681e51a31022602d83a522ce0f04249841101120f941f68d7b1ab645c49388675195235dc68c8d79044e176c315864310aa218c0f88cf103424e140dd829306b61a8c11e868525a902266b381fd1fa1016e02d8d6707c6407a02dc3df07da34f201ac02d0dd600d4044805b07be314c7de81f103ca3cbc8a28f7e81a74f047a640a583be07c49f08f60811300d4308802d0dd602243c99007207a0fc49f992891f8a01840f28f86811300d437286eb0112401c81e904b1bd6177c1f8849b00624fcc33b86751f8a411c82487c708420edc42b40898c221e4a02cd2fd12d500d6314802d074a459c1e080350112029402c907b01ba07c4069405988ea15bc31486110caa110c33f823b0816068402c40a5a12242047c380a50059022601a808881a7219c7e24089a2e218a41e083a50c2200b406980af011241ec06e81f101cb077c7b440dd90ce3ce2069d09121023e1c052c1e51f8900d6375802d006a016e02d8fd08113068c03093211d661b4495792a30cfd)))) (q (q (ReplayFast.packedGroup 6 0x137660581e9183d128e03981db0c02143c2a68543098600ac25184dd19d21fb4419854b0936127c6288bdb0d0e13e416882d9264230c42db84448a9713542a483c70a1e1534282802b16dd13762a483c700e6143c2a685430986076c2518505007600ac19d833509ba01846028bf909a6126c5b7406180c2438c17780f926a64b3a26ec0730a1e076c251804d0df9128e300807300561e0442784a319d22fdc0ff8bf489471804015913880e701cc3c14497987a07fc616407380e6125c0268c870d862e9c1008c2e892f1bbc24b44a184ba021224bc04d18f2180463c8825188e00ac2a1854d00760e642618c7b092e2f8c89882bb274d125e2ec84f0892b00ec15d9375025d0ec65cb8201183d01ce3c18609009a00ac2a1854d0d1a1bd40398c49189e076c31286871096212488290e5106a2fe48a38b9724ea0ec424984cb0d3e11142f88c4b0e2e314a1d8c4cf228e2e5c015870f106e14cc5ed847702c241fc5558a930d8a0c7454340738dea18240158595228e218c2ec8073092620dc24a8ba517d600bc25184970942212c42490a721ca0ec494744a1805618921d8c60908c21c0c2a483350e1e49d426e84090f96200c647818102c202f41d88aaa892b124c2ec860908c21c0c2a483350942125425286251096212442690a721ca226c5c6802f24ea4a3c26784dd081214cc3e5859108ee200c2a5818120fe02f43aa83b18e621172039c8630bb216548a386f50c120e7c01585430a9a0ec422284cb00e61f1e5d28b8d09e313c47024073a29601cc93d87da876300ac2db85f11bfe0ec45d281ef18350ec62ec86870c4a212c85391050f8e0ed41d8869f10ae2e82431c04d0b2a451c37a86090056150c2a68c85173e177c3438af90fb61f84872886324ea133c5f78073099611142f88c8119121c5c34f4073954614cc039847714512fbe24984a5106e2f9a57cc5df005638148a58be7092620da57ad13910691a360268c790f061a34412cb9d04023092229c45310551e0e02686c305a51b7661881ff183d1a3601d8c470bb2182401585430a9a0e642618c7b0c4a212c42490a721ca209441a8be322f22ff22a5cc8f18a620945f74445808a3bc20bac78302e9013602684450c4e17ac01587130e2206842e888b700e623ba222c675009a152c07b86dd0c2a111461581e71831111633b854b005603dc2a78543088a03dc19d832f047a0cd4386870f0d1a198c5be8b6d15ca09ac31f8c288dbb17ac389833b0e220cbc0d085d10cee005411e81ba8d1b032423b8397160a063c57d404d8cee18340268ba08c1b17ac3898711007641ec12e80810c4e440212ec33b065e2bd2026cb970bba01345d28b970bd61c4c38885430e1a15340d0825d174e184437585d11752130c5ce9361093626b212ecba5172e00ac343825d171a01149c282930e1e2ea49b093ed0cea1cc45d1425d974a381425287e110c631fc34f404d972e00ac64686f1171a2e7437986e5172a2e9c269909c80571b0c12e80c10c1a00ac342862700991a1634283e907c63112342cb9b07ba2e5a026c6c304ba0304306804d0c0e00ac2f5868d0dee1bc40d087110e26174419783350e1a19dc1c986dd17262e549b0838912e91836361825d0182013401585eb0c0e1bac34287130e221c3438781a11732310c1fa8c550cea318463487310c1a18542e886f10cee272c631871718bd1836361825d018201345cc860d03ce308212ec02b15f21434308861521a23f64361804d0a920cd419c854d04ba3fcc26682f90a0a30fc6098ba707da31f2609cc13173a2e545c884d302e20b5c5454c1387da30dc0f58c12987f2e6460781eb18652be621e8471087a11d419a832f072e288236ec3e3183e07f4618443d8a9e150c21f88770879097619785430672153435b928b098d00ae57c86c3009a09745cf8c5d1fb20fb41f486dd18da00ac25d8bbb02ee2f9a5c7c32f066a0e5a510c39b1f2a277c0c38a2095f3013436190f115f20fbc1f08b9714562e6a57cc04d0d8643c45cc8c5507f628ac6214af581f608f2515c04921651b0e87b805f00ba0cd42a4818287a30794608404d809a30fc1e844f386760cbc0db81bd0be208f2026c04d176213cc6248661976206842fb8439177113ce026820103de13cc89b8c0a89e706842fb843918110f460d0804d172e17dc089c43917222ec46488b9e809b0e9c389833b0a9e1c442a483350a861c3c19c81a1073a28ac2ec83fb09e610e487485d10bf61864089804d00da01a403183d1171e0c041348b8b17222e9c5d182db049e066c57a8af9039a19843619152822728ac1fd81a109e610e41f98113192b2e44648c1e91725044e0d083a708720cec2a783390a9a00ec96081bb07b244c4089802923fa024407c8823984607a460844f394560fdc1fd85f50be216dc2ec839d066a0ce41678ae1009a01b40378063171e2e445ce8ba1174a2e2c3018823174618ac1278c91174e1bbc17b84f29923066c34382db0b6a1b1c0e64c7fa6c22ea2515cbb1145631665cf8c3f80c643da5d8c1a10bd61dd2515c3f918f228ac1ea8bb10ef22ee660a81e7184d2ec63778335067244dc1804a2b87aa30e419a8339145607ac60a44f38e221c3c30e84f294571de493390aa896b32146248c8717ce1a1c25a49fb95522a8431f8a5288731c4c38883a70871) (q (ReplayFast.packedGroup 6 0x208a002c00118aa2ec463680ed000231545d88c6d00c231cc020821b188a1764015870300ce30443bc806f05a20bc463a86870bfe001463886251092455436584cf111500162ff86870bb20e74315924b2246212c42487350e662144853884322aa45bc320819d000a067c3658417083e1c640ec83b480cf000462a8bb118da01846398041043631142ec802b01ba06d4078815f18e218ac925884b10a2019c320415f874e15240d084310a4903c65d88c6d0c06176401584f117c103765d88c6d0c06066c2ec839d074e00ac389854f0e2215242a181a121d211142e88c7517c218643438e0520d631c2030c00118aa2ec463687110e1a06842fa8c8d0872018403dc6f501b9018660881ed186901060008c55176231b421e802b065e0ce40d08041176e01cc637806118e617d46469263230e10e49b28c1103de2e6a030c06101d901ce389870d279d018662285d90842057c853884b00ce01cc377806080e71a5c62285430e1a153463584c309362dfa033c71718ed018663a85ff0c4901060008c55176231b4622802b008244840dd82930bea31cc03082bb00662f82030c00118aa2ec40768c6c80671764702875f214e16c455240018066076c030800118da019c639807b00e503b661a81ff184501ee01588770be2308c10081ff03d22e6c61a8c1100761e0422284f318ea09045f040738066000433e80610066076c0008c6d0bb218040158c23040207fc0f48b9b186a30443c0861b18ea37fc57a8bfa80cf308c10081ff17360e6461a400180c2076c019802b0bd6019c6468be100021bc49a140678066018401585eb00e619c46388455179a1c4c38881a101da185403391570ba200540de831b18ee308c197833500f503b6030803318e601cc3388c711846076c015833b066a150c2a68c1104c209240f28c351fe62f8426584a5160501ce019867f00c200cc63785eb00561c4c19d8711065e0cd40d0860f0ba200548a18c23047a31dc039807b986a0e4c1c4895480e701840ed80330a861c342a68ff303ee2f842658c73094a1c5c4d6406183b600cc21e802b0e261c440d0807b00c217ac30785d1002a450c338833b065e08f4039841912f901ce00a8c2900e6211460b81e704ba2e82030c1db01da106420d8061190221dc5dd406180f6076c076841b02d603c443b806081e301ec0ed80ed083603c2076c07b01da0adc43b8bbb089e05ac5d542b781da01ec1c88c271776113c5e78845182a079c5cf80f5056d0e4603d80ed01e305ac227860100562f440788bc50c3608040ff8b8b178e1e046ff8bd51782383441a416b908a05ac02083b1181208041c88b90876301040f781e917260e4602e80f5010105ae5d781e9175903b607680330d0503b60ed844f006201ec01585f10722309c64480ed02d62f3c4228c1482d7076c019843d0056150c386870f0a9a079c0f28b9f18720e64222816b190a132c5f383b3094a1f7c5c08b7f101a1d2c23740f1979e2f140f48bc280f7076c019843d00561c4c38681a1089a01ec64588770be219745de841b01e2320c1c8c6011c0d03c6388897d0c4e192203dc44d03b600ac2ee841907222e8c028802f07661f94853877310960ec461580f103fa079c03d8c3b18323fcc3f38be9029e30021d8cc830c0238221c8c637089a00cc21e867d06760cbc83d844f17a608f418bc03b04bb03d4883424185264bc20edc033188a09746248241189619c40ed4241806631140ed82410c6e097462485eb0e260cec388832f0342183c2e88015037608f412e8c490bd6068438887130c1e174400a81bd037621146058033087a0cec60f81e7172e03d4979424180660904622425d80663114226844f189a2f2442284dc8483113c5e441db889a3132000c7110e1a1afc37886e50de60a4c6358c75186a1274000416b8bb2177c642415f80621dc2039c44f17a101862278baa809b11ec8a89210806701cc287804d006601846248b9f02be32349a1879117cd057e0268061189200cc5cf80730056321424d91490fb61f8487290bd1e7616bc6438bff109e2ee2030c03307620134039850f00661c4438682d300c217d464680dd857a4d0c35f4061809a01cc019860105a6176401580610be211143e38201253230b2030c0730a1e15342a184c3006618040158061174a0804616406180c21c3424d8b710e2e4a645d4406197420804614403380e601340198c8d073201840af80dd17b207fc5eb415f809a01cc0198c8d07321b7403040dd805601340398033191a0e64030860104810186287934318922f9c24e8060800305ac26980010eb5018661c850f065e152419a854319120e542d2859707162d6a019c03b00e6143c026802b0e220cbc2a1870f067215342618061189232142ef849b03b630e406e8bff02be0b245f384b5037a06dc019816b213a0a942db85f10fc214a426786e304ba1f141688a07032e0c5a0afc03b21bd037661c849b0bbe143c1e3832f0a920cd42a6813509aa057c28380dd06220e445ac41db8bbe00ac24a8be700661f8485e914717fe1354708406180e6143c2a68543098600ec015833b066a18040ed84a3189e13e46748c03092e018460d81e91859125e251849689f300ac3f490a700662fac24b8495888a0aec24a85f104ba45ea251c1db0c0201cc01586430946451c5f981e917e9) (ReplayFast.packedGroup 6 0x148c48941f7836a0dd406e81f70a2e148c47f41f780ce097433b867527b61b943a141b5874e0e9402d874b0ea225ec06e89670a2e4fc2019c3a7074a016c01989750e9e272c0da8517048106d61d383a500b60e34688403380ce17242e285bd0b9a06d412e8d1103ee11d401988cf04f224820fbc25d074a34c4013801503ee021c379831f025213220dac5231219019e03381b484bb0e9c1d293d2848303744db41fd874a0eac9d741f7935a0ebc4d041d78a3a26d428989a881bb162c06e407b874a01ec0eb83ed07be0e9c033805b07d634cc1d584771a160e340fb88b1010e0f2446285850dda14120fbc47708e20e9400a80df01d232ac8838c9a83cb34b40ecc3f71a85075e03d806703ae11dc1d383a507f205bc7d980ef1141075e1d383a500f6019c23b86071a5a34340ec81d7118a146c45041d9874e11dc238801501be03a46569107193901ee1d283a70c0e06d402d81d908ee0e9c1d281e51ffa405c2388fc101de0e3445d88b1075e021c46086f300f507961d283a7202e009c00a802307c6076c2b4856b0ada11dc05a8dd901c6233c45d917d014604c4453867720360b0c11d41db87520eac2c4855083b30e9c6a083a51a62181c0da81db03b2005401184711a2203a405a8c9e83b711dc0da41d983ae0f2446241d7a32216144609085075e15ac45d41b5874e0e940da8d311a820f746a741b5874e0e940da83e907ea3ff20dac3a7074a40241f19028833f0e9c1d5898682d715ac92b406780ce0e9c1d2816a833b0fec99a416b82d634b41f28d2e82d70fc41ef8d3e80cf0fe4033415f833a067c3ae411386aa13fa078c56723e24a0a076c37d02fd03761d383ab2501036e1c080d786aa0e5a03dc3a507564f8a039c78f0a7501c638785872109019e1d383a507fe0fb47fd4033802a440432a8b9d1a22019c6758033270a33f4983807103ca3482038c3a51a620af47f98d63099232fc9ed84a51359019e1d38d410caa06a40f893bf1a42075c8ab82f11bfe1bcc7c58d6519a6142c9ed84df136d01861f18fc080934404067404185da44ea019c1a30ba2440400a90d6805f16242d2402b9c5e4f42002c56d01b500060028041005630d4611800103fe31b2000c041000a0004611802b186a143430a83d0805700ac00090d1057a17dc22285430a9a131c7ec402b80024344197833910aa0014000850d0bf6434401582bd0066010463985d70c4a0104002800121a20af463980330a1a00bc30f8c750bae1a1c2fb829310964414351849321d62e6c1008c22808328ac0004033800214340178615000a42cc0248c6c805f001400090b3009200bc37b8c6c805f001400090b30092208a002c00101820014859833b065e4724042400580020014019802f0cc200042868c5d0c2a30840f38c0e805f00cc00280dd034200042fb84390c4600bc019c001000a17dc0d0811317310016230871300020e9438885f7000a43e428686150d010016000850d0066001485980610c1e01046404061800a0004859844d1916010632a80c0805f00bc86840338c460004868802f1929001631b80010a1a189c00090b306760cbc11e84610a1a152419a867d018219ac002402f80e20cec19a82d304020aca002c0af25dd00060009137008200045d880ed17710006000803300820004621802f000a118421e802b034217ac0308c5f0bba10641d987df0f72019c10d916f00e63182033c001188600140308c5f08320104017802b0bba0ecc3ed85eb073a1c4c38881a122b2450c00a85d10c2a057c6078c6303d60af46194041800a118421e800100560cec19781a1008217ac5d88c43173241ec0308c5f047a10640398c61062e019a039c7130e22183c4be85d080c300045d88c430bd60014230843d00561c4c388870f034221dc3388bb318c2106c634897d0ba218449368c6480830104030406788a22f2a030c0010067001462e80330002310c2ec800508c210f4015887700e62ecc610821b0062106c41e87df214e1ddc42580d7179601844228c610bfa1892030c1e9181d01060d0804100c21b0c5d085f108723252030c041074e0014230843d00561c4c19d8711066a06846408c4910ee17c45dd84390ba2309c20d8c150c32320c130824916010106002863700671184341400580020014019863700c2019c03d8c5d00822e7a03dcbb10c1a2e62033c061000a00cc000802b0e261c442a1870d0a9a06840338c4318ba0e742ee85eb01e23fcc03d8bdf0996318c70284a50fb6057c2e889ad0e2e31a20afc5fb0c1e184430a8c6118ca303c315868703361d62078c001186600040fe8c2080cf01845d88c2703ce44dc60a4061800a03c4311800100c2019c61981ff1841019e02082d280c3019c0208b93226e0182033c0330baa00040158b9900ce429c42586250bfe0f3c3c08c6481e3000406e913701db080460e407b8e221c342fa8c8d00f501062a483350081019e0008c43006618dc015839918c638145ef82bb094245ea019c0010056019c6218c5f0be2308433b8c5d01da2e6401d81bd052607fc61983990576318c0198bde81db19dc62e80dd84023082033c1a11762019c64085f10872309c60a81e718b1019e89b8549066a018460481ef00822e4a030c549066a07a41008b91008316ac96040058002068462a8bb118da001463785f10872))) (q (q (ReplayFast.packedGroup 6 0x41e0c388a0810302040de8f948103020409880670b92171400a8023031e03741b9866f09e603242a48101020602e41ab810683cb0dcc429419983322552098c067026206f40c7897a826315f40de855b026219d4230865f05a649441cc873d112620242cd81e512aa0654477439986ce0dac4a242d38afa06f4040855b026211841cc859b031e143c16943998e0e197c41c883b1112200439e873706ce256c4b3840922ba115a0dec1bd06aa019c2e485c5234a19ba161cf1904fb3d4c0f48f02837b063c04081bd0262009c00a81290b220e620dec0670b9217143378189238223a2098c067026203743a781bc8263019c2e485c50cde470409841bd8312244a098c06709f1020603385c90b8a16f41d3801d002a0e9413e82c308ea19d4339866f09fe04c426e84b5119e02040158279037a248227fc0670e2a1d2c26e84b511a616f41d3801d002a0e94040802b04f2248c0dec357041e13fc0de82388587019c161827d09f3062422844b593221d2c4ca4451921a1d2c48943b59a7a12d46a6427d831a062413e8475114109f622883a7206a14341d2901524ae09f41f18d5b003a005427c808084fb11447e5818d031e143482e83a5202a10442c885bd002a09f400183b5037509f611281f30bc607746ad87df1f1e1ebc793824304f914362de80150caa19cc3388fcb20b207d40dd800289f3019c29e85c90b8a19bc1e1c0c9078513ce064818089e306340c488a089bb13744e5875112f513763a7874b12e911460c68189114211840c780670b921714013866f01920df40c0817b020616342288087234a4ca419682ef04bd13560c4890c896b0f846b744a391620614474410783ee041c75a44a1819221fa24ec9670792255224dc3ef1a5d125637592a080cf063c0334431a21a4fba1d5c3c908ad04c6218813321e5019e03380dd831223a2033c067092a00cc0438027002a0e941d5831f0dea1bbc094849a80cf164403380dd0066107c29940dd810e2552033c5c50b7a009c00e8015092e00cc06e895511de260c033831d063e052c09881bd22ae4efc738449b899614f417244978dde4a8224ac18911dd1156376868288a311a44aa444588ca11a44be41bf888a06fc4b7444f875e39aa222c187120d10f61af86530e4d10e61af91cc886311d4161c5730585107e1c082668763107c9ec8d22837f0ed41d891b3037d0e4612c82a8837f16f400a81bf123e24b449e8391004e06ac13581291c910f3e6598cb503ba32c21d8c371236624f41c885bd004e007400a91d7010e0e5c48f81bf063a0cb4094935303563924064827911950e4600e8015010610c44838119127a0e441e783a7074a1adc18f898b0762107a218c907030e25ba1e7c067079d105e37886f51a450f3e1e7843d120e10e437883b10862105a1d8c907022a0ec220bc6f70de20e9469484171a3510e621e83a5087234cc2228d230dea35ac20bc4a5135214b420b444582c6241a21ec907074e0f3c21e84311a8510f64838115074e1bc437b84391a3a0ec698d8313061e25bc49e83b1129910e6483843180f2262a1d8c3550761107e9ee83ef07f63f7220bc98b079226d21e8cf151e02079c67743cf8066262a1d8c28506320b221ccc5c90b7a005401183cf073205dc1da80b90cba38041d8818911ae18fc48643b1937e18fc48f4399879e005401183b5076202e40c483991b290f3e4ce818911e90ed61da8907030e4e4c4b743b5831e06249c988e88763247c00a8023133a02e40518d948733028c46b439392fa028c48d43919352046c4834317932e046c47a42f191de06244c542eda1a6166a169c03312a90b0e1d483a524790ade0c388fe83b715b438681da81c70adc07180ef1b890ade68a80e91945090612085a8856707d40ee8f9084bb16142834241806611dc45b8033030a23ba0fec3731ea907de1b890ee83af0e2c0eb41e5874a07941ef83eb204907961d383a5200e0fdc82141d7871a3e9a0dacfc307ee3eca0ccc95b075e2582019c03300cf007400a808280c33f047e683e11f6d00ce019806100ce07cc0cc4067874a0e9c01985bd0b8a01840338607003a005486b81b507c6079c7c041b5874a079c7ba419980ce00cc1d383a50ef63cca030c06700660e9c1d280611f6d01ee37692a080cf00cc1fc83ed074a0e9c02d8607003a00547d981e703e63dcc86c8f2480b7405c1f6840307f23ffa019c0330e2a019c2de8027002a0e9402d807b1a62097433b8675253e357c6888d61037a04c42ee862b19d632fc112864110b21d8c0cc81f1054e34843798d6280f700cc1d383a500ce16f400a81b50cee01ec94f81bd0de6339479481d707be07c468541d783e234320dac3a7074a07940cfc3df07d634ca03dc07b0066016c0eb80670b8a16f41d3801d002a0e941d58677253e1c940de853d19ca14140cf86ed22ae3ca40ef8cf680b71abc0fe403380ce01ec1d3803300b6271406e89b527e226d41d383a5017619d41e481e480b701ec01989bf074e0e9402d806703ee06d41ef83eb1a6619dc33a8d351a6e1c5c3988d390dca34ea0fbc07b006626fc1d383a500b6019c12e86770cea4f6c6b086e50e6235920dac3a7074a34b41fb8d430cee19d46a28d470e2e1cc46a486e51a9500ce01981f7036a0e9c1d2805b0e96019c120825d0cee4f6c37980868483) (ReplayFast.packedGroup 6 0x162400d802120f21b0e0bf837d019d1aa60c2818b11c910c600d80250b1210c20ccc19921cd1a9e2b491ec8d0b1b142a646438ad214c42d044178d0a14c429784170b9e0094248856d0e1a172c01092a50b3a480a20bc41711d6061445942a3997632e465883e119821bdc3788cb70546331220bc685004a14c4009801b00fe1aa42e3852f215a16fc8b3812f082e190c0c288aa8c8701e408f8313197632e465b83e10dee330220bc685004a14c43538013003601fc35485c70a5e42b42df9167025e068c0d088dd113a01dc0908cbb197232c46598c9307c2077c321841723e51aae35586c31d2a0fd474446c387c60fa474546ab997632e41ee8cbc8d531a1429885cf004a14bc248856d0e1a23dc2c481e50aa22574354819111791aa62e580210c16103a353c013004202cc09993708d1b102483346858ada00ba283c5050a0e1b0409a873a8cfb063c4814661802600940d381a1058e0b1435b812a8c93245c08c88d48c8f161c91c4643813223522a6c281258512fe36986cd0a4e4d3a0b3c64502ce1d1c29e854721520cb431a416786520ccc85485410c69056e2ca84be829f053c6688ecb02ce38ea0a7c14f197a056c73f414f82a2053c68f426584ca153412f4641833e34b2312c2652236033230ac017001a02d2307c7050abe1f2a306c4250a7212a2305c5890ba1181e1be90728bff0df4064817a8bfb09b4873444d87524802224c707089211343e5888d0e6d17ee994801121c50a7614e939a83b7083c857825f2112076c11b45f58792138a172c58705c9130e2639277098506660cc87d48b17162c3a045f195762a5c3a68abc85ab0b6416a8f6685af3b1416b8eb881171ca429e87452116156200ac08b007e00522f5c6d72559178e03490ba8bbf18b430c84d48bbb46a49a7832b065243543a186690a4d17663878381210d17562c288708ba315ac23985a6802b00548384297802a0a5a2e6c01510b5172600a92d68b8b005435345bd802a4d5a2d8c0150d51033600a80cc8b5f005470c4437802a10da2d5c0150f29165600a86de8ab3005478f454f802a4aba2a6c01524e5152e00a86488a7700549514535802a4afa294c01524b9149e00a92528a4b005432344ff802a47f227cc01510c113ce00a90f889e3005435544d5802a1742014c015005112d685c85c1081d128e85f800d10e912762c586d50e81114e18d90c488a341fc54981851431111623d855f1d8510fe01e83be88773acc17d81d28753066443d43a7808e4f12028c05107da149a1d2c5330dea132a1ccc03921c50c5e242852b098502b619b832d058902a600a80a901590ade71a8cb7029a332a083d3c3020d076e00a85f124e5041e5ad8b610a2a2a6a013c5810e0e11ec2aa859b1072222440c873708a6138200ac107004e00540c584a2820f009c00a8107116106fe1af86530e590666444848e81bb03241be90ae80e30df48c740338b1a0f0a013c0dd075200cc03883a70a5e14c40ed80bb0332009c0df856b0b3e0e9418b839908761d3415b8463206910ee0c3890c874b0e9c0c382b711ea118c74a42b787920ada1ccc913023626c20dfc02703320ea401985890a5e0e9c84282b7066a41cc1e48bdf037e05dc5d941bf81ee03d41cc41998752005447480330a6200544b085890a5e0e9c013811b037e06642b59085093a2f7a0dfc015074e0e9424e8e8881bb03740df43a9802a25540c388ee87330e9c1d284f88727150c2a485a681bb00540c780dc85e3024c0b5c35302f100569c9801502d613c40df40678e96483a00ac16b037e00542bd847508c217242de837310a6197403382f10066143c0c488f511ae14d4486406782d606fc0338071096a021c33d86f70065090698481e103f63e82011c847004607c40fa81dd1edd008e1cc81df269500761ba8742802b008c0b581bf00e216f400e80152376019c120803307261a0422886f70376020c03c8469074e0e949e584f300050e4e038867f048205ac0df84690c6e0904019850f02d606fc01191bb171e0e4c21d90850aee13542ac91cb25050e4e12080330a1e05ac0df802323760ea41d2843f0aa615ec2cd883b10fa4a0c26a424182d60bc2011c16b037e11140b581bf0482008c27f80328047005401180b900ce01c42de8995072636fc6f78df50e6237cc3768dcd0376148e0f8800289e707c468f424180e21a020b5c16b0482167c279451d87ce1004696416b84821474038816b048113e63428c5517320fd462140278482009c00a8531025513ce038816b89fe1a02098c00319f64cea040c37902fd01c60988081037e11c40b58655074a0ea42b5843f26d601c427c4131826213cc04081bf0482167c28ec59d171e421228bc32f072d13ce09885c90b8a13cc8eb86930cdd14360f981dd03ea33fa279c4f3026217242de865d010206fc120868309ff1bdc04344f3826217242e28359234a20a43374131810206fc09884f30ace076c4d044f38aca04c609884a30262256c04081bf08ee13e42048081037e161c12092370c1625d42b4870512c20e04950817f0d8223a409a84f712ce15fc23d914d210504c609884f309f302040df85c90b8a465433744f3810206fc2c38027003a10c226ecef51e0a079c67143999eb6078c7d642d385a60e2c1c38fca85a73fb41c68faa837b1bdc34141318316)) (q (ReplayFast.packedGroup 6 0xddc107825f039e1c341af81db270e13fa0edc35f0e1a0ddc10790cb03b512fe25f86af0bb91d661bb8337051a09922d8c31b0b6117662c785d8833f0fb40cf419d87e606723a3c00121b1175629585d4862f15a418b42d786660b5a36fc00117e10a561b4907c849b0d3c14a41c9849e09320cdc19b03910c9699792de86470c8c19245b186ee16c236ec5811c49196e1a9922e8b5f15fc97045ab86a24af227cc31b0b550cee1b6907485af0cec2d7427b86ea099a0cbd13d09f221fa06fc35f0cb6471a05ac27b04ea037c13d80b506ae0d6c36e82d70dbe04bc0cb46df915a00d43ad46a987a21aa416b8035115902d69e68655034a068411b8013004202d49c982d70dbb24940c785cf806a24a206fc27b2726037c1e8427586be1b7a0d3c0af2609037e13d827508ee16a40d09393002600940d385890b4e15a406f86dd0dee04ac2e74275a7261d1c13a87590eb7063c4634759a3d200d23a3c27311591d160e18e688e871c349ca427b8092246413d827111460b5c48a40df8346037c39d8f6903c63f5a39dc1dd03ea3e821e8c3d10546239239bc1a3034213740ee81f319e90ab6182828105591b7e32993cc832f416c068819724911b560d181a11b3636a40ef8db884f709ec13c89188d7f12448c2469b895e3c7234cc3b7025d19f63a5919e8b6b1a6c34c85b48cc3069c0d085cf86b60b1201ac0350a5e173a0e5c3790395173e0c3818b23a222722e6c5cb0b8e16fc2e785690b9a0c5a28bd1d10da905ce0d381a102e510c63308013004a069c0d085310dea4a3220bc2cd0dea0b1201ac431082e00d418a8908806b145c3a683830dba105c181866106b60ca42e585c7030e062c324889d0dbe23ac305919508ee00d49dd91128a2f105c18a890e882f0e0c36e85c70b9e145c371831b07061b74330835b0b96171c0098021030e062c20b890f113a182c8ca866f11e202e446c86630146374228bc3830dba0d1400d80250a2e052c0c38649121e237c48488fb0e9a0df48cf88d9112a09c43eb90e68c9316240bf451783460c6c36f82fc882f061c46a43d1854619f21e7c573244d0b5e0d181a506fa07a216ac7510e9e2722161c70f0702422a124c24905860b5c75f42c385b60b547ad42499f5e0b5476240e58346068478c80e51f6108a613587c8844b06ac1358f1880930dcc0244131911a123a075c78d2335012628b81a5034e01241ac833c80931cd402440e181c208a41138f1481c336941128dc6809301241cb808706aa004c01280eb025204bc0d181a104921bcc37a91e30a1a4f1c07081651206165c06f40eb81d619240988717127e046448441318346068409888dd268a0a9c1e740eb802600940978129058603aa1e7ccf103ce3c0a161c1a303420b0c38b893f0356392472381e719610b0e72c82251cf104c6098822502c233c2098c1611a31012684580490e6a04c2124c3d1079e3d940f08d1682630d54097802500260d5409480eb0262092449c8903035604640704249834606840d291e304d6062444e88d903d3032412f4131810e0d5437980eb004a004c09481a10dee1bb40988939120626240d5811900f232c2098c025002604a420b81ab03d2172c2e385bf0346173c0d08189121223ac950869d121e23dc234874b099204c47ab84330b9907a60d181a103560f42075c91d03122352071ce151df503860d181a11c92391c0f48e5481bf068c0d082c281ab07ac77940cf9a1207847ad407d88ea0412024c01300420344059807d0092038c6e280d51c52004c87a40498026008406880b301be03ac06a80cf0026008406880b300920382079c0f31ebd01262e585c70b7e173c010804903463d7c0d08003034a098433880f383c63f22067c1a3034a006c0d080210cee19cc13080cf1c1638740f18e2681bf068c0d08d9b1b5203cc33b80de81e703442e585c70b7e068c0d285cf004203840798261009103ce0d18da90342366c33880df83c6370a03ed08b06aa04bc009802101a202cc07480f301be01f435f82490ce237b40d181e91b5d092607981a301d236bc0d28261049237ba35fc1a3034a006c01086770ce609840678d7f03d23612124c249031a24a203ec0e301a2004c00d807c882f062446e43cf83e6077468242a38312061c4b5412f8b7e068c00980250b9e068420b86fd0d7e04bc39a91670e761cdc151811b126a01e41e747378026009437e812f082e1cd439d893712fe01e408c81a303420f3a151c11f0e6e148403c85c70036068465f852f215a0a8a39bc1a30342263434e873719891cee2df801322ce009409785cf0d7e068c0d088dd121223dc475869d0e7623c41d78d391efa0784796473b91d6171c00d84712172048435547379cae078473347358026006c041473382c632ba396c72d02ca05bc0b88cb68e5b1cb46908163197d1cb60b681611d011c0e381872d02aa058471e472d8e0632fc0a68cd28e331c0c71a82b702ae334a381c16502de056465746fd8b12465a36fc1a3003600940d387ad02951b7636e86a9082e171c2df8013003600942e781290dbe1bf438191d108ee14c429786bf22ce42b408c818712a2257434e8e9b1d220f747524703830e25c237ec18711591b7e0c389308dbb239420b890911ba16fc00980250b9e04a42c48431232e243c35f88f70e9a048434e8eae8dab) (ReplayFast.packedGroup 6 0x179e09a82168b5f153c21186d509ab046c47e44058b5e10144734437826a02f492744058b5e108c4b2854f0ac2046c1ce89530a260e8c254880f074210144b987050afe20aa202c5af084625942a7856102360e744a98513074612a440785e712f220543f98493246e4acc2308405115e17ac1db84d508e6250c499812d086e0c2473d45e787460e8438385811055153e2d7854f12be14c42a785af0bce25e4353895e8a9f1bf42a745cd87460e7c2e6454f91f2108c4c085cb0bce26bc8ed89ab0e0a153c4d285eb128e04dc2bf854a8bcf179c38384230dfa26944c085cb0b02085c0f281350a9e152a2f3c707084616bc1d1839f0742254c4af89650b02179c4ac85650f96206c2c488e70a36138436a86c5026a02044a145e78a62179a36ac7070b02152a211c52f08451aa640784a88a6b026c29344238a6a108c2c286a90daa0614479809b0e0e0e741d183a10b0620b42d487fb08c2109229ac4230b5e1cd413d85348e6b061447344238b0a1aa4211873523a216a445c88d10d261cac45280a300a91cd62d78734884716bc2118735a3a222ba211c7070b0a1aa436a839d07460e7c1d091d1117222d423185bd0b062334278882d10061fec22b8423084a198c31b863f012622a484f88a48dab154c2d246a98b0a4aaa2a5c3a3073e152a34cc81f08bd16be0c385ae8cc319fc32ec6a5025516be2d784dd11e516c61e990bb0b6e00341e045af8b5e107c2d8463387820c5a2efc06d2171172e2e585210a3626922e5c8f90a2623f22d7c5df0b6216bc95086c1237e474431983a3073e0e842e5818b117e1574289857f09c2315c8a646338316230a2efc5af0d4e16c22e7c61d059d16c62c485b10ad216bc2d245598e0e0e8c1d085588b6316242d785b10b7b15b42d245b18b6216bc20891d10b7a173c3a6818b11a1173e0c588cc8b7b0e741cf901f207a0efc1de800d15c116c62de85cf0a4216c40c5889e8b9f16c42e5c18b116916f62d7818b23a222fa2d8d1d10b5f172c2de85870b62062c3c885ae8b6314bc2d887050ac6173c0c388fc8b9f143c1d1839f25421b042bf85cd89e218ca202c39d073e01d420245cb8a5e14c42e5818711f1172e2ae8707030e23f42c0818b0b5e13c43ca9195111a16c446d874d091d171e01e90908b8b12d400783c08b7f1dc41df45bd830e24422d8c187121516be0c3889e8b2b0a1490d4559891e160c8d6454f8ace15844d5454b89e2206c271453b902212a226ec56b09b914d60c289108a531d9c22b4527a0c61092292c3a3073e1b142744517823612a2159c35521f9038e15980e289ff3fc46b781eb1f4113e627c902507c6410a27cc3fb07de401a278c3a107461f2a26ac56d0dea1bbc3948329208912fe03490c6890f09240bf44378ada10cc9c783bc886710cc9b94431850247aa1e8c0c904c50bce179811902422a8a179ca7902362c6216ac0f5250d004e00984868587004c25f41cf8026073a0cbc013032d0056009801482b7004c0ad42b98026177a054c01301510a5e00982968547004c3ba427580261712124c0130b7908de00985b0819b004c06641e1802610da0d2c01309f1068e00985948343004c2ac41738026153a097c0130a9504ae009853a81cb004c29a40cf802614a205ac0130a4d016600985248093004c27f4035802613c2014c01309a900960098028804310242d74013802609d434c804907a1006e72381f51cc9004e00993930091004e3548013003609dc13880b5125e1d442e7401b924a004c47282a304e622b41358919025e11dc1ad84310b51004e01081a3034200d4072802300260b5497480bb0702099c33a801b00b2033c069913e8037171c00d90ad12d625444b1846926b1004e0108013004a16248cb812a806b00840b98035227e0b5409782b90862145a0b9c021002600940b9831b025105ce012801b0042443400990c30642163415f803505aa14bc95585cd025500d60d1801b034244c49a24021803600943d781e100420b5497482c306520bca010c1e10346069400d8025034204bc124831b0296162429792ab006a00840b9835b0de608dc8f191d1250d00862e585bf0026008432e80b90ef624643c18dc4849304bc0d181a100460b2c33086f1006a179c009802101721dec36a41e183c206840d1873523c507863d781a30342078437b86f10dd60b2c17e8249025e25043e2894e83c3068c0d087b91e1a3d840f087351a211ee60d18013003606843dc8e491cb607840418cb48f8b1d444a447b98f5e1cd40a988e512121d4401a890282a7054c0b48cc88f5f068c009801b0342020c9a247ad86da360a3cac5890f2315b4904478d9dfe1e347ce81e11ad11e360fd81e31a01016618580590ea2253a3c1c9710c7e255a052c0a51ee23c8c0f08d2a83bf077c7d047819fe23dc40f18f228ef724640518956848309049848f0303de3d4a39bc5850a5e4aaa16ac2d51375191e2c4864725a513762c484710b4d0b5616a89770e9625c2067c1a30342137439b80ce899342cc02284c88c5b1a0431686828eef16dc1e0425788f6095a3b9c6d1051a0bea255c561024212aa243c5710d5e4d3c32586450e521be41958627090e13523b8c00d2175179e23885a88bcb179c2f287248ec70044006814a8ebf00ec8b4475b8e9e1d2c54e45dd8476076e8688440839f))))) (q (q (q (ReplayFast.packedGroup 6 0x10249288a850b1a2a5c0d48093055e294498380ab014e29dc067919902fa1e1405e91e4855f0da4104834f01d629dc94f8637225e1ffc3d0924081d70d3c14080ea83532a5c1b482ed14a2194c1af9307087a08f453b86970476081c140834b024206a409c87b1055d0bb654b857b152a10241b4855704120d3c05182ed15260ebc39087f50ffe20ac09c878f050205e453b8499253e1ac43398e0285db2a5c54a8a93075e1c846eb87f526e604e494f828114ed072e176848e8293072c0a4933d1ded060e91581828fd307ec78c47e581e6000a0c1cef7267e060a3f0c3d72779080610081e71f4107ce10081f31ea51e062bd91ce81e7387c07941839dee4c5c0c140e381c63c347b081e31f991a9e27685088b673da47eb81e31e3107b629f853d0b65077e3c081df03da07e478144ff89fe1a9c69581ef1ee1077e0ef8f5289db1df4282429784320dcc2c6817f052e023c27646158c2a4a1a3efc6810c5a19ba3edca730e9629c236ac28102324e6211cc49d02ce00a20d8c20f06b6426411c92f30cf618540d886d48f9b1214282806d22691f26242852d24bd1f1e7ec823a8bbb13dc89f40b1816217723e2d29113b6046450347b98c62023c207459586361652353c6a709fd012e042804a8b934be42e442bf8df20afc37f42b580020ad224dd00b033a126c7fd44f9891614221dac4f907691ebe89b8fa321251a5624586948f0701fc871805d02f91dee0e182dc8eeb0db428c477180d200922dad3931f29010602085b5025609823b0c1a306fd1cd60d0866900391c9e202818b030a2a62087c10f04bd08be103822e8daf02d49c746d58e8e098a348c6590341124634881110921199618d9116884b0ebc212422b8d8208aa005c00b0cc91a9e10193628b271a9c2c98ac08d4f10140c585588b6b1c44865439d873a16d20cdc39d03351a661ce87608ccb0e7441845f7873a210a005c39d001517ce1ce91288423084412445598ab213742fb8593153215645578371022629f42c49197272217ca2fbc5931532156426e840514da2abc1b993910dc229622f9ca59110e2ada2f3c37106ae083c8b68eb48b57046408d8b228517157c34e939a84df09bc10485aa819b0a2c06645598ab22afc2c9c185080915660c6840489e348ac0e9806b219910162028a1f030e2772202c1e514864e4c8d98a0913e213c42c49197147a221c2024525a31244ba28cc66308ca46f2278ca4103122772264c1c3061609c47ad445f86b618a435a81b30c9e08ec8dc85f90d0600fc21a910a885f0164341440589ba28d2087c10f00d6052a1d1c1b7230e13221d0c61d085d0e7e1af8133077a4dcc2f98726873b10140c68189113e0e742028189031e239a1cec39f080a06241ce855b0742242c8e089110ab2236a1d0c39f080a06241ce855b07460e8438289110afa496c2ac87cd1036236c44283c30bfe00cc70985450a7a04d447e86970daa1494287851911c241b4261439f880a15ec1ce855b07460e7c1d0887f017a02ec950865f0da6117c3b3882d083e10bc63344378ae200d4392439d880a063c1ce818911cd0e762028189073a10dc3a5837310a6242a1ced2e9080a164c1ce4437880a0624488439d880a156c1cf83a1083e4a8405d92a903c21b4c32f87490c5210bc1ce84f1100610da1cec39d073e310462d85f7181a078c603442fa15a0f6c034842e86f71b5c1bd8545051a449c89286690cca02d49c78028851b0a3493e408b8e1a4c6494f835d0d6214fc29e864b0c8a022c0d083310d2a1d0433480b48b9b004c32586450b5f1b64367802888b708541244405880a116c4b68187120913a631b934e88b7101448285e7080a13a44cd856508b61732274c4050b5e26cc22dc373080a13a44e180d71276116c8bb894a8b5f10142f385af0ace46ec4de45e7880a23242028185120917364d985af880a13a44e18707073e0e840fe8033017a24ac2c186630b5d13a6202841f136644fc09a858f0702060405e857f07460e7c1d092a101761b0432f869909d1147e2a5818082cf19940b341838b1a033c0c145198a32147c2e6451991f214644d245cd8a2223f20cbc381032d172e87684ac8b5f13c4401845e893b19a424e454fa362123a2a5c0c70186009226ac0c72499116e2c0836b0d8a04dc2928309050247d222cc3790636042221bc86f08bd108e0e182e2880b153c2498423086e26142e5843708b2153c2b0839d074614ec20244598a9e108c26a4405886e108c2028459137210ac32f854b10060e7c1d0886f08b510de2a785cd0b5e10da2e6c54f0a2610de2a584050a9e0e7c1d092b1086e085a22cc4050a9e11642b085cd0a26179c36a45cd880a153c10b81350daa16be28a88ec88b31c1c2a584050a9e108c1cf83a10ac2160c278880308b2115c05e865f0cc6249c1b890772349152e230854b0aa64a922a5c4610b5e17344c98423130a16042d4850f0a95173621185af130a11842d4850f080a476c172898f0d821c142bf85cc8b5f11842d792a48a971c1c202854f0d4e17342a5836f063a470c360813527151a9e383839d07460e8441785cd10261b14254811b11c116be23085a90a1e16bc2b5856d08c216a428784050d4e15fc23189a3133e0b9438286c10b991a9e2118463133116be2c18707080a153c1ce83a3074220bc40984a90b5e) (q (ReplayFast.packedGroup 6 0x29fc177937684ab1d341b3857f08120d1c2b187051202198c247888d112222543c3887d0f961d9c3eb93a5261a120c240838f0c7a18e434b821114fe0a94005c1790142025c20e800b08ad08be54d81bb158a2ac452d82770c7e2a6c1a3856304aa29bc1e184a10aee2b1c1b3874d0e3e21ec44188890f3a1cf432f8071014608ba12ac63f15360d1c2b18255158e1d34146425584122a6c1b2863f10fe02f405d865f04aa1e943cd829581463d3a146c3a90e3d06ee55881bb14422a6c21c857115720a341c6930714fe04b4553839f0242113a146c4390a7a0f0c5378a9b04e210e42b88ab9260e29fc09681211cf108f62c6823c8457050c0a341bb94422a6c14a838d070a296c55881bb06fa4aa42ff8033078603245638abf0b06151429e8707263229fc0398ab923524d3c196864b00e20994339828d25a208a2039d19b08f601ca0ddca5b068629bc104856501461364546822b158e1c1c2748a7f06ba1aec358929f157218dc3258f4f204e1e7c13f876902f2045416681bb216621dc00681c303a636ac2528db489d3028c14080eb09d2409a115c08b10fe44fc05d92a114fe02f409a865f0455136652d80a306f60b1c9288ac714fe2afc331858309b21e143cc919b1e9e13a62748ab889b310241bd8ac70e0e1594444880110561cfc26c886f08ad0a565108a9b15620a5412192a9158e1f5454685ff00660f0c09a8abf084614f4362888f26321efc3ec8a7e8fab296c54d82c714fe028c13b937e852b2a6c52d8343156229bc1b2820904da22b45468295158e160c2478663112222543d687a90fae094c0e490e6852b2a6c136808b14fe0c140d487d50f461eec14a48ad94b609b4104836506860dec1638ac714fe1c1c24788950fae439c2b280a3049922ae3318281027522a653186c514d9229e1728780852f0a5c2de48a593c202fc538446788ce2782451ca5f15922a0c4438abc91430dac2c1845727521cfc1e387270d8214bc282430b86160c4453a489f8c52193c341481d88f6207244ec4631f69139630784e490b7216c1e94871a6e63944341486f88c62a9a294c41f157e15fc0f0864f0c524a8436080bb0cbe44fc341813508c22a9c3ec83c90a521f023a1c10f0e85216e2f1885a90c7103c3474641a7ae016c3204861952e048453b485b8c3244dc13148599f7a372c20d8fca90af3e9c7d5841b1b7121567f18dd308363fb2428c09b014627323b0c57f0b25108e3b0919f08462a323b0cabf232a29b2211d19514c50f3621187a682b716dc0ad43cb8232046c58f415b8cd2056a005c3cb079a002a390d29f0d620d74983831f0e424882272c81b09c9108e3df84228bcb059c33692390ec214f432585e50cf5213609b86c5210512de1048281069206ac25b826b276a1ef2425c369041209ac8134691a146420a32cc1ab0626392a163c35d0d624a7c18d828524090ad634e939e84230d6c1bc831b050a47ec9b682c725f64be415a80e5042117e60b38439087a14f432c86910d4a1d04334802888bf078435a864f0c5217e47b181b308be065c8dc48398b1e0e04975887e8eff4aa43bf477b8b3620e440092c90c4912de1b4877a88b7116c9634211842212da3bdc30f0ef521168d2832d106b03249aa85fe8bcf4b6409541f78bfe0f0c2a480c906fa07dc85785e700d619ac8ab4013a69e004c325864501c9205637f82fb05f2189c97640a7814e205401988348a07140c27a86f8902b20544228f94902b06244228815014e470492187749093197c333873f04ea4e8a40ac0a7108a16d40c488230b2228848e08815103d211e3da81ab055121162c683c3014d210e3ad8a9e8917122c93e4837941e1d2c5064833875e47ba114c101020600dc05c40a7814e09ec11445258c7e14923edc3690fb508a611488371066062453448378452062455a4835831206344ec4833814e0794053822903122acc3a5848f111a494454491b3272629ec3f98a548fb7070c9d94229814e079411480a7031229c43ed9393102a292a418c18d13a108a605381e504511dd640f874b104908a6053808723660c741b9939303fa0e5c05e833f03121dd41148a5f15922a44541820904d61c1431f80a306d24e5a114c7070e96198c52e8a8f04522a02412c18d13c5208e0c689cc903f06344f047758eea297c5648815a41e18fc0518524901b070c73147818f021a0a114c2090451108e18784228fe70db438391d28fdb066c1294781a4d61f7a39ac0c107691c8619892048dab2aac1d78abc8d0b026c05189f68c8f0e04323462588ca1e02160c34b0da90ad616082b486df170439a42b386de0aca2fec36b0bf90a36368828c85ab017416a450786d6141a14ac381052911262c1844883931c1c0e440278a22009a2fec1370d0917361be8624814f063c0534557a41e2942053c0a703122a522aac1891525029e23280a68a33119454a44c38aae1554556435f86da198c39f84570d8247fa176c11b16290abe29685cd269d08f6067817e814f063c05341a9868617f20a3c049020102ae01c80fc814f107c7ca80a7031249442c68a9514ca2a1454e8a9f06d21d2c2478519111a02f443e818102fa483c94183290666050c0a38a510c6e012411e40a78312107c5328a9f0cc61c1c7ca858d014e46a424285710d761abc2968329098605fa053c57b152a) (ReplayFast.packedGroup 6 0x10ac17280550361095e95885850e1a47042b68296836313dc2d440218dfa00844ec8aaf155a11ec9c981e514aa2acc04c91b3154229ec289869d2332477c2554021870606c438a855925624e4c05e825713b6295c96587f5100246cc01081ec84af4e4c10b8135256202f438a8253236607b4236851325fd094e4e68887236627420d8c2530e0e07942c98581272646cc0d8425383ca2784564870f08560dd42c392a90d26191c04d821700aa4bbc41c846725a22ed41598761036108fe090855f086236541818099072a0d5c52a422f8afe35d20f6ca5315522a8c4438a7883632b0452e8abb00e62a020d4c09d0122021c8e88477272646543ca86f70dde229a04ec091012e2a5407889d50efe2a7c38381a90b0a02748f48a9d0ac64944542852f232e46ac5498a970a7e11b41d7809b06a610242c1822f0a4e1fd43ff87fb111220043c7888306be22840bc919914ca197c24c8a7725ee06c204ec1a90b0a1dfc54f870713aa2a54528809d0aca0d3c2979197152616f454b846d153a0ebc31f84270812160c3ff91810a4e1e3c24c817883531dfc54f870713aa2a543938581035247a454e85630b12465c5498a9708da11ec1d784090a6906a639389d5152a294404e81a9153a18fc2c4919715262a5c98087f50ffe20043d0826f14ca181c05e80208353275454a8a51013a1dfc54f87270b0215b405f8a650b120df430385bd0b4e02dc02a817f017a143c54983d5026a0f240108de71bd62014398819b8eca139a078c091247e025c0488a9501e22a74382856515324654532819b153e16048e8853115262a5c23d84090cc6183c401825483374a8490591d1227e1b042b4850f026a10242bf881d152d03c623b91e90f22474491b8a510aee161454f8a990e0e0edc2988a7700e62a5a050c7cf09721c9204bc0910352025c0c589d8812f1144136837f052a1c9c0c5852f0b5211848d5853f24a20eac2c49197071e0ebc3bf82cd0e9a094c1b3809706fa181c107841d0f5e197c0f692da812f10243a683af0b52118407886390c7a18dc2c1925106ce16244e782570cc6123c04980a1012e201c20e888d017a0ca4199860f20f208fc23e847f0fc2096c0cd8f7e852b16248cb838f075e1dfc166874d04a615742898409031611ec383829502ee0e14354429588f616043a687071056183c3c2880f111a4664253919f13a21a5c10883aa84a702dc42882531bbe18fc9b98e0084db11442c49197071e15743bf82cd0e0e15b48f491ab10a21c9c204857f068608ba12bc9db139e153c1174253831627320d4c09108ee06a48ca879514d22acc8e8852f15422abc1e48253071a0e2c3a68ab525420e843778fa884a714bc557857f15420f242c48643155a11ec2878253156a123c446888f10fa1d9490091a109c6138453d8a89026a1b0422c42538b12190c29792a1227e17ac24a83a10ec6410c81a83bf07e6401a0d4c09108ee06a48f48589232a47442978531113e169c43881e10aa6094c12b838d0e9a1b5444e8aaa84af11dc8e88531232a095c5358a67075e109212bc47723a214c444f81e10a5e16242d3826d23d246542a98253068e123c331888d112221f43b3871f0c6e095c341829515161bdc13887d2852b10242c08255154611ec307426d88722aaa129ca7104a62aea12bc58906f21354839817f01860504124804921c204120e4d2a10bba47420d4c09108ee16248ca879523a2190c29785a70aa606a41c6838b039217c412b825314e1095e382874d14be2aac561863f01461024231844e84a72b245548ac10e0e160c331840904ad07268e8852f0b1211dc32192a110fe44fc2f586ef01861d8c05c83bf10ad06a623b91d10b12169c2a9852f0c861e548ca82530352292c5388a670c7e483c8c48422835310240d487050392297c52b8a59091e160c972425388ee474429785890c864a8443f913f0bd61bbc061876301720efc42a838710b1072631f920f11061e7414a41a986ca0d145648a5d0b06198c247820904da1eb44488895017a1ea43eb907304a606a41bc81c9151d095e12b8254889f15fc88a44398daa10962319014884729ac2318832883b41cc05e91bc8757062c4e9438f8316276a1c2c57f24750dfe0c589e0868711ec83142cd8316278a13ac311150508be2ae840908c61092048c09127260b34562809106e62ac452d834313be09d456391b314fe1b8453791a5010e0cac196831d2596160c44381bb151a1fd455c836b111208ba13ad2a904e90d0e1668ac514b60d44558863f0e0a02441b991b322ee0e5c53f8a8d065a06ac14080a3106a29bc10483691e7d0b360f2809084eb1b84537422f8cce19ac13a865f27521cfc55f86c10a5a1a544248629025506ee96d926b0c4e19ea0d2c66d06fe1b4c96d409194422a6c11781a5071a0e1c0488a8d03762b1c1388a6f041e0df42ff8033019204d455f842304be1b1444781c1264d06ee0dd8a9a812313541388a6f041e17fc1e180c901ba05042a38049028e024407e867321c2092212ac57f0812118c1d541bb894209c453741a5845e2ac40dd8ac515360694546836304aa2b1c3a682cd068e22543eb930f071d0b368cf8abf0066123c5374255951a2a6c204845f0a5229fa0d2c1bb158a2ac41178a9b06f2494455f92e9158e1d3412a8a6f041e17fc06481a504be))) (q (q (ReplayFast.packedGroup 6 0x19a435c86ed085d0d7604a828303ca0d740c4824086bb0a0c9c98283012a45dc1ae848f0cc622443d48189149a1f6c53a435d83122a0a141c095031e062453b41978efe065a109c02321362b2a0cbc18f012a065c9c9818f012a065c0f2821284e706244184213831e02540cb8273063a13c42058213106e064e0c9824195061d2c540421384260a0c1ae824088174cb49ba90cd03fa4ca2141d159010a4d12139c095031e021c0cb421384d609cc4f340a5814a456427f41979402064c53b41118742222c9664095812a063c109845f01b644fc09a887f017a0e042c7932f0312294420f81e125d202ec54c86b5150a1d8c0a5865f2542065c08886c10fb61e9c3d587650ffa49543128a97152a15bc1dc84ca84271dfc04a40278ab611ec28880270892138204ac18f0ab6025410986bb23664c6494f85730c6e029c0c48a9516ca2a6454f8a97260e11ec3838a51014611943464213a366062442140958ab6063c2c8857b012a06248d98a9f091e224c404930b014e2a5435d8465020e166a04fc409013d02562bd855b031e06248d98a9f0cc6123c446889111261d9c4048095014e2a5454c84650812166c04fd25b09a2115a04ac18f081606248d98a9d153e02541098a50812b0d4c2ad848f111a21f438e871f1126202444887a90f0e2254331836d0e0a15ec10487d1012a11a454940958d1618ec10485db0c6e0d4c2ad85910b36107454b8107093e16540bc8a85013e025411382830fd9107623a856f0fb62a1414384d5004910368cf8a848817063c0c68189236627521ddc6b704210eae0d380eb011b0d84046407d815201f21cfc18915010a1e0a08286872311d40f086290c9a1a0a109c35b0caa11d48e4840b0d06084c313866e871f1b449c141db88c2072a0d3c475015e19540ed81a68157447401fc03f01550236387838101764a8443f808d227d0e0e08180fd08ea02e214dc5670e0a0d240518231241e21ec44281390ed20a6a1bfc28106d24e74223437b85020da41c8436386e645dc42242318c7e028c118920e86bf11d49d841b98372270490e91590cf50d768ac909b21ba3f5c9d59332853b0d34382887d05390d1631b90c885330de4243422d8e0a488c14c871b04590d0e68f8d2307e6346a173c32b1e8d0b969ad8aee852334940b08e84811b023414842cd9aa241341f58d3e83df011c1e041a19abe417c0f78f92812f025c09981a08567042c87d415b82b6462c9d441539ce2054c719815d19690ab69ae8b4a852b10ec17b4259824e065a0d0c097260e025c9c981a083531d8c88e41a18342025c0df843d025a0e7c0d48b1716a62d6c5a581190a420ebc74686f5062639ea0d4c1870343025c09981a8812f025c9858097236606a40d0818715b5068604b8721035206840c38b52834306a404b835d235206840c38b5a8343028c1a780972632154c29e929f0c6e046c0bc878b0f3a061c1e1924115f9056e2c0884c81230d24104809081d715cc32887250d4a485c194865702ce06849a38028818b031492c409783ca025c1598ada812f025c58b818714fd025e04b834904b22a6c598811901d62d6c15782c3240e2d845b48b530bfa1ce414a40eb85020c241a482cd16d21c1c1b582ad16c200cc57e8209027203ac3d88b5302b60b02166d2a9083e4a8489f8afd16c21b0409a83690afe47d48414259812e0b340c38258855b16042fe86c5026e1a4212cc28106c60d240d485730ca2195c90382970e4a078455c8a6f0d2e2b1c0908209055a1c1c12c42cd830e2a32078c6450c9602d42d7848a812f0d0404b85e501e22b6c58b8b690e0e032492883c304a62d842bb8b5300e609945ad42978ae6194423a86570cc21c92078c0970192094c0c380f084a711d4129426586ee4d3c8d486450c961d6419680e5270209920adc5730ca24eb204bc09715b62c5c54d8afd0692082413581ab023249441bd8b690e0e056c9a792070c6e2d4c11692f50529056e5b0857f15362c5c08c8adb03560c4c0968b5b020e01cc5a985730ca2195c39281b9052d00d60b3815b0069025e04b82b3830e296a04bd25106f6061c04b42979c961bd4729409784ee0d1404b8a7f14de2b1c55f85730cae194423a920706da1c1c18881ab0cc61c940dc800315721a5c2b0812105621ec43d1838508964462012c0a90049094e1bc84d502f6094c0804295813a15940bc426fa242426c07e426d84da05b40ab8cd884db349c0aa8ece84af1fcc4464253828202a211fd1c51121009622084430776103401241eda63214f41e141bba33604843c441b18f461f6a0d1c4090709024633186dc806b059c21b80350c96024405a40bfa1420b8204ec0a315b502460d18e1a8043024404e81a900420dcc10b9251026a4e4c8c880b7017e27645448a55155a0d3c04c81b1156a1c1c1b58257156614bc8d985a914f604b402a81210502466411f8d930f0a1cc433187bb027229a491a82e6817f4e4c05b802123224ac4928837310a209b412b826f04a614bc8d985a900aa02fc8d2832d037502fe0f68851016e08641df80bf14d6292c4438a60817f02fc3318a57075e3772129c25313b509be383885113c22a3c52e8abb0aca0dac45291a506aa04b45408121233203ac6c5920d0f1509b610b939310a206c48c8825713c6297c4518ac90dc20d548d28a728363) (ReplayFast.packedGroup 6 0xc119909b020901ee03d80f2811b2aa452989fb150e299c38280a30502212a039c08d00e60a4c0f6809480e7063c046807302ce481c0df934f2352062454a8637065a2a7c52880a3014219cc549912f0fea200403882550cc62992050c08d02ce481c0c481bf00e62a7c383934f0c6e062454a8a51014629dc8d4833f0ab61abc2b885790b32102489790670ffe11e43c78179022a131c26580a11e62119c00141cf90c2066e08c82ec82cf133c2c88533020e04b42ad80730b3215540758ea108ea062454a8a9f02ce2a5a075c18910c102e685d90cf00d205ea046c073011706240ec4073831e023438a872f0af2133c04592a90bf203ac161875303122a54096889911c62a5c04a8a51039e078409080730ba618a4384870b17ca2f7430085f6811b4aa41bb85790b2e0624046887f227e4a8405d81a7017a04d4360865f01722a4c31283c903362012118c32d25b5073e1d092a08397299453b91d314a1067e29c845682cf11ec20485790e0e1f2c401881b08f6144412a83c90e624eda035c18900d504ce2348a6680d700d40358475099e025406485ff0206094c06ec76307b101ae01a847500d6021c06e858f08164a8206ec06b052600d41af81a7010e0c7418184cf06c613c404f80dd044a043e4558a4e81bb292c45481ab033e1bb47ac406b852600d41d58293006a11d42678133069601ac38280dd06fa03241e185ff0202094c2a4810f015e0d8419e8207031e2a7c542833705020dac88840dd826601ac1a5855b052615e40b381cb046203740c78a9f150a095c19b40dd84121c1401a8253017a063c54f836d091e198c06e41cb834e00d2099c293006a04cc14b823102ce0d7c11240dd8f5a22343ae878710fa1c7c38e8227053d027e539822514bd01b644f81e080d7063c54e4035806a037404a806d013e4e4c01ac03503960f0c2bb84a10312126405380b904ca13442cd883b0f0e01ac16381cf031e2a5c8cd8a50839700d40e5887f017a062405c80a703ee15e424c826509a21dea132c591031e041a122ca6914e629c41aa8a4a8463063c52841f7831e2a6205cc18f152900d601a80b901bb07dc05385ff019245dc22740b9806a128401a80b900d6062413e406b8bfe04d41e1857701920df40c4820f0222037412f865f038201ac1188141039e06240c78a9f09562a1436282810d6508c6024814701fa19cc05fc75f047502e62ff80c906fa029c0c480b9017e0b1c0e7c18f14ed02fe053837d019217fc05c83c30a7a151414980ab017e1d8c968822907061abc9a7926f099502fe06482648173083c0e78742806b0254118803500db021c1818693242a0ddc053818925d221fc89f80bb25421d240d48763017a030c09a865f0d8202e403683810e0a02fc52a837f151102fe05f820901460a6c6db82451b9502fe527862505020da405f438194ba2a3c22c837e80db06245348a711496189485a920e806b08c41bb80a710fe030c01a818f011a029c89f806d10fe07843278629113e03e407b85550e6a08ea0b3c18f14c900d61c0858f0e1e15c401a8167064b103c19242318986072c04fc231013d10e606390cd00be040a118c0950312139c21c84e90312119427f409f8396130c0c4809503ca027c55a8a5f14e62b2410481ab0461027e0f280a70312027c52c8ac109b2129a04fc189012a027c53484ff94aa0d24104866322ee1b74544409f8312079427f857b0ab6027a27fca711496136605183548397062426881ca8987130c9c984d889d3119425344e788ca29a226cc18909a3063c28c44c3a726072e2ad80a70312063c54a8a9f09562d94532809f8cc6072c04f848e8277198c09d409f911a22443b3809e87630ec41c3802a89734764446413b850204ea255c0a706b900962b7802484630d4411840a18ae20282253c0a7073d09461b4825086bf069c1af42b58abe0ad224cc4c30041122e367848a86df16dc1b74495812a2bca1bbc293012901061bb8040890f197c9d944458242111223fc1c31e050aae1a481ab055511f63fb88110c190aae18382aa88cf363c1538df0860b0a04182910e88bf1a1451d445997da05dc5df409f8af2027a09dc307027511263f98130888b144422242c7863e3e5414980950892029c0c4831f08b20b1c13ec18f152a294454e80a30a4a09f222cc0c90bfe113e3b192d108970f641c14449852602542ff80c908ea040c02f8101006e020a16bc2d70c69111e0c4882486ab1494033431f86aa0a4c18f9103012911065608751153110f6561874f153109f62ab8a94833f16cc0cf827c887718a434141d98eb62a7c3a88ac8833f1cec2d9405ba7ae190402d819f03b110e62328ab4886f0fa481b42d585aa4d9a218c6f1059507ce21881f3266d10c67eb87e91a310806999820127563f5a206d14305950cde2068a9e82230df410792b906b6179c06e40ff807603fa087c337021d01b60368110885f2a3c3a58a90885716ec2db86e2884f2b043a58ac2827b04f401444258cfe1a04211c62700b10e7e0c48aae84a30824135825086bb062454c4283a60e0b1a013d19f0d8a223c3b28026812b025414191b303122982141c095031e065e0c48a64812b0d740cb828310fe02f42c7809503ca1cac349865f083a06241cf8a4d14f618fc05186251c4644ba20ec58f2542021c23a840b8e56)) (q (ReplayFast.packedGroup 6 0x749a64419803a296a20ac01d142d104e00e89fe8817007456643c3803a29ba1d5c01d16150e8600e8b82873f007451b4381803a11ba1bbc01d0ead0d7e00e875486bb007457b4355803a2c4a1a6c01d16790d2600e8b36867f00745984337803a2d02193c01d16850c7e00e8a3e860f007455c4301803a2d6a176c01d15d90b9600e8b74858f00745b042c3803a2a6a158c01d12d10abe00e8b66854300745a9429f803a2d2a14dc01d159d0a5e00e8b20851b0074505428b803a29fa13ec01d164909ce00e8b2684cf007458b4265803a2ca212dc01d1655095e00e8abe849b00745464245803a2b1a120c01d158908f600e8aa6847300744f94233803a2b4a116c01d15dd087e00e8ae883ef007456d41ed803a2baa0edc01d13bd076600e8a4483a3007458341cb803a2c220dfc01d15f906ee00e8b78834b00745b4419f803a2e120cbc01d170d065600e8a4683270074586418f803a2bc20c6c01d16f5062600e8a2c82cf007458d4133803a2c12075c01d15c5037e31b92448197026c5aa40a781960922039c01d16ce03ac06f801d02ce2d545b380eb169a2a742988b5d0266203c40c80a700e604d489f8b6a82cf007426e8b66826703ac2878b4d16ba11ec1d7855d0a2d04c62bf873f111e22443b28767033e1382075c01d23a22d9a06fc52f16c501ce00e841116ce465457f80210cc614542ae8b4d023601ca067c56d0b4102c63888713005102be18a830f142102a619490c0814f15fc23d85130be9028600e82e4813f10d42804095803a2b6c0d58b1680d74b140144067826a0dfa013c01d004d00d62af869d0e0a00d4417882b102621ec2568419051500d62af869d082a104c2e5828a804f06ac569401d831e009c01a8363006a009c0c4801d00d600cc0fb4035803a009c01a818906ee025423a81a72762019c52581ab0266000a033c01d004e00d41bb809f034e11d49d88439031201ac0338095014e0d4c2ad80a103fa022c0618143019e02a408280eb05a902861128a58813f019c0c48377003a009c01a80a70e0a2994035836d03ee4944542809f039604c204fc475015e195494e81010162030c11e4067831202541bb801d004e00d40508475034e4ec404f4027814e06240c680a1003a111c7ca857d06e6037c0c989d3004e15642da858d03fa0b1c1398281234a021c196830326f6059c4ed40278142111c0c4818d0326274c1b580df0afa3e5405383530e0a007433e8027111a276c43e92832366475c13988230502019c0d5875d13b2087c9b48f18832745dc7ca40df8142111c0538189031a007404a89cf01be15642da9251104611244e940df831a06240508447139e0db404a83771f2a029c00e844513b64e4c411820903560a6c4ec936901be3c8c18e89d309e211fa06fc18d0312007404a80a7088a276c0508447139e0db47ca93931046082414d89d90ade0dcc97181ab04d6133c2be83530e0a156c116824d0c6e024c22189d703b5029e0c4801d032601ac053837d006607dc4298ac0814f00740c9803500d606240508377012a037c0d391bb159229c456080a714b9037e0c4809506960ddc00e8193006a01ac0508a9d14ca2a7c0fb836d0e0e49442478a85111a0a043ae81cb040e037a0c9c189103e3e541ac91a5031206344e783771f2a00741a0921313a604b43e284f10e89059e242852d0a0e42dc16740eb8c6e0a32066c37d049207447a180cd0601029e2479251111a1fcc54740a18312028400e8f9500d6107c0fb40a1803a1dfc20e8034803b0634075801d0312059a00ec01d0e420634053401d863e03ac00e80a103250076050801d106d029e050801d03122742050c01d1f2a0624050801d2726208a050c18d0692029c0c48195003a27641a0921313a602844ed40a7832a46ec053419581d6062400e87748307026c56a4167803a27543a789e281d700743bf40a7803a3e52045c37320c901ee3dc8550803b022c00e80a7237611d407585992366069c1af8189000609040d5807a81e30d240d583130561007604581e501d600740c4842681d7022c20e808b06ea09ec00e80d703120e7c53e917715160d2c07592130bf22adc0508a5881d7022c13d801d1582022c13d801d06ea035c53e834b22ee2a2c34992a914b203cc536408b831e03ac00e808b052e12aa045c0f1011503ae0c7816724a2065c078837702ce029c0d3809501160abc90b83cf025a0ca48c38183064203ac5428ad102321962075c12d08ea166407581c31cc102860d580a082cf00740788189087903c600e816701e20d740ca81f682cf107c00e8189088103c624e826706620ca424580f1054208e2087c34d01e709ac0d582090e0a0da4140830724461c5c193407388f609541d7853b10050076039831f00e6079400e40a185020c1c0dd407b94be1d2c52e401d80e6165c2cc808706060c740c4801d085e4e4c1b1809509e201ec23a80f3021e06e4050410f956a1d2c55940f39496043c52f40a1814606ac122808d84d6070c779407b80f61e041af87e480f71bdc8ac8fc724ca3e2200ec087063a0dd44148693065a06948f3807b08ea021c414836f0d260c741ba832d034a479c0c4809500f6007426783d3067e164404680a101e6125c1d140f3892e038a050c53301c6096c84d805a803b19d4376801c811b0234550407b80f6) (ReplayFast.packedGroup 6 0x189c3148061079e485c352832d02790766030867b0c4e18a42b68e0f21521a94378832d005218d40dac5470b49048618a831304cd018638a8061044608b2067c0cf0516048418340cf823209f2030c0610b52033c33886f11c1d033e2988061019e47a41db81d9079e383c096921d1e7a06d41798795036602dc0428c931b2207ec6c441b58a6207641e78e0f26e601840da41d980c21a9435686f523d20edc31684f3042506d60ce87950109018638a86730cea4a7c9a782070d5a086c116847108ee47a49198055077a06cc030852f0dea3cf4010812d010a00ac1d8829101d2089c22740618ce61c5410d822d08e211dc8f48055036615b49a782070d5a0ef491981d90cea06d4030421b840e1a9435681d90ce64d3c33a870d0682088c2b6847108ee47a48548055077a0cac19481b3036a086c030c24b00c1086e2978238836b46ac79e41b384362b7a030c1b3036a0182130c085073d08e62ce86e70dea0be417d84f30c621a3a111c34104c9081e33981dba56e383c13241d98d5a1972009c5310025037e06f8b2d030e2a1a06fc1d9069248fc59a834903b211dc8e8808723662a1c29886f50dee2c4459980050d06037c59c41d99426061454341c187821dbc1df41b3878e01841ef83eb1f7106568ee80a881e30d641ca40a58c9e06cc35e91b8805b00b49c98a20805b28848bb91b304721dfc0ca802d082a1b14202858d06d6076c11185670d820dcc383834f051a04641408309035604fc3d887b70f6a05fc3dd81390ed2220409a82dd040e08240bc81c108260e0410e822104c2469421c81af0e3e19ac195831f0d2e1a549b4805906f500b61b982390efe06542c181db005a104c089828d22ee1054184828106d60d3c0d5813f0f62469444487bb065a1cfc8c682de805b08e43bf819506da08241b985830e0e076c1a7826b0756105418e84690e7e08fc446888f112207043d9875d0eca1ea413f832324360bdc202813521060c7c90981d90ace41b4146844102320a740788717005a0292234c77f0cc606521d5c26b0412160c0e18663047f0db411f873e813b0274150437b9e221c5c78a4337868e0d440fb4241a27e019443f422d845a0cdc12080212376062e0c582c2804f009c1aa4337866e09061168240866f08b404b81da845b088c1168265812e2882116c22303d9031e2c680c72621088e0f2833723660994184834b02320dcc234939303b208b470b832d0446065c1bd883507550dee10481ab06f5088e9c9822d23660994184834b02324aa405d92a110fe44fc1d5865f0d8202f409a836906fe153429b87bd0f821e1c3d987a902f204fc1119118806b00d414d4467858e15fc14f801d234511663788678886f15fc2c182c7083e06921cfc39f00410b361668459086e119c6a044aba16e42e2253c15502c238e21d9c12d0962464a1cfc12d0e5906de0db9121007604121c0c09901460e7a10dc21b013249fa073c41b070220f2018c03108360fd407383b307033bf41c04317862e18ca24ec18713f1126e0c38a1c830702640c144999f56058c7374317862e011c837448b9bc240e42108ffc88ff028c4f7446f8b5a16921b3cfdf1fca0f8c68f436586ca06fc1b681a486cb0d9c1b281928163189c31480b080974874025427d823609f2234c1850481065e3838705032d0f361e68250814302840fb422b8b1a08ac0be431186220a2a067c5850a5e033a233c45907ce357222cc2cd086e0ff41f28d42886f10041ff8436859b0b34826840307da40aa222c4451e910ace25d82b286170c2c88f8a7688870ca4981419d8886126c0ce851c889332e465e83f31981111e18a830f165d11160b2816f196633040f18cb08887126c22183f507ba350a221cd3307d23ffa157c0f910fd07b61578187048106a69b987c6834716242b685a6806b00d428781a3035207b4223844906c645dc043840b04660c0c0e1828106d203ac28d82ed0b1a107c242808b031e04d42c1866305ba1acc3de86c10f661414160877d0d2e140a0d4c52101d5068e01a850f23a2162401a919708ce14842374035888606a4222852f0a6211640c381a308ca164c01a8461256202f410b813509ba119c23492ff08dd00d62c485a70ad61dfc042846708d200d4237c18513dd11a60c289ec88cf06144f5403588f604640c289f513ee160403c80351979119695882170a5e16242e88477018645dc3b183d92771068e56e8ad915ae13743828567056a2b540d1880e88b316242b681e50b4e06140c3844f88ee27a2222c1a9088604641498449030a08e41b19177010e102c2788233092e1bdc0e181b90037006c72d41a988860a4c09685310a5a03ac176844906e6061411c836322ee102c2788233035202e40e1813707923af2221c1190526110c09686fd0232110c2228449830e07da222c293025a0e8c2228447830a08e2222c36322ee13c44d3803926f244c2221c185030e110c11c81f706c645dc20584f1101a08ca221d1d113d6021403c8cbe83bf4a8436680bb0c2e1b5c0f040a5814a426c0ef444186260a3221ec2b71c6a1cca162c33900020b1221cc30905021a7484a4291852205b40b18cc2827f0a0408c813e886b06fc0e1833e855b162c1e9415b8cc6056a00ec01d0559025e00e809680430074010409d803a0272028c01d00a110be00e930e884f)))) (q (q (ReplayFast.packedGroup 6 0x1e603c802e818b00bc09e90c70d5502d604b80b4817f00040608fd9085a2192015c02b005d02ce2f790ea815b0f2401740ab86fa42dc255885b059e4d0204ad2d10ec602ca03cc367248e346c1f48fdc80e300bc1da80c103e5016e03c802e8093048418882c2807f0b34017403386c601240888033019217fc01f92d10ec603fc1c1403fa32a01240888097019221fc0cb837d030215dc29e8545006617fc129802100b642cc0c38073058e0a840fb809d007e159c204863f01e611848c090670d2e11ec265830080b703241298021030e012402d8071007f465404b80730192094c150804902220cdc2b3809d00660b1c1be85ff022a00fc0bc82490f0a0314400865f04aa00ba038c0ad059601c433382368093016c2ff919501920df40ad81450282094c05580210242059c1338119009209bc04a8e4a809342bc1078049028e19cc12f80bf01f9059e064815b04a607620adc5ff026a00cc064887f232a08b40ad828b0586091412682570e9a0c120add1950bfe04d401980c910fe061c13382c7034a0cfc2fe80f18d8a1f0c410846680b70df406481810a7a151401985ff232a03c418d825305de02ac01083d103d20ba4107821504de08a4124867500b603ec0c38267012a027408c8d8880b700bc07e8043074a016a078c0330bfe03c419041338e9a061c12240ff87b217fa079c37d019203cc196807126aa097c333831b028a08dc17a82cb01fe1d1c37d40f381920df40c081030202152401b845b01e303243b192d10222112a075c19d005d037e02d802e816b1c54116802d016a0c641cd40b586f203c4510408f875e00ba033c08f0ee100be0d18067053e02d45a78587254e02f40098b4d0ace1c1405d865f01d64fa401785a9168a15a42308b47081203cc5a481c901bd03ce23d822e81d7068c03380b5169e0a7c2c380eb168a174422840eb80ce068c05a8b4f254244fc27b8b490a1e1b0409a829f0b0e004c5a680eb0b4e15a45a3847b081215fc27240eb8346019c14f80b5169e161c95380bb08221ee4950913f09ee2d2428786c1026a004c5a685670e0a1c3c2cf855108f2459206fc06708a102d6033845100ce068c14f858908ee02d43218b46816b019c0d1829f232a2bec0758b49016a037c0ad8a9281d7068c033923f053d02d638381a300ce0a7c2c4919506f24944549818115f61e4423b8b49017a198c2bf8b4d06a6159c8e884dd0c86143c5a28b470812046c0c6847b070a20b43c7880f0ece05e4254841b08b9019e0438067063a037a033c0f300ce02d40d9823d030a06241b980d702ce4e4c07582e501220d8c0994067836608f40c2818906e6035c0b3808706064e4c075809703761c1495092e9094244fc36080df00ce04ca0d9c1b3272611948e841b383be1bf48d980f303ca164c0c28a29145e280c34e82b5102e1e3c3b591990582037c8e1835709ba06ca079c0f303ca46cc37e852f235616a42b58477004206145138a29145e280c443939313d503ce13d925101be08f40c28189012e00cc0dd9393236604cc1a980eb0372059c079822484271a9c37f41f98a5e1c9a0efc4dd0041068e0d184dd03b3061c01041a3830e08f20c6cb4525ce2d2205ac18d0b122aac5bb8187169e07948cb91b316fa2dcc58e8185056a28c440b85d127261e3c5b6919b15c9012e1e985c30b8202d2009c1e50e2a004c11683b70642012a09ec449027a3a2c2008e8e827b0fec1fa8ea281cb026c04c8ae6816b42ec00b80190d7d018638180208097012c09e8715002608b42388021019a0edc2b6870d025a02d40d1852f0b3a018432281d9010a03920ecd2d106fa0c92030c04b027a02d40ec80610cf5076638a8013045a15b403086770c4e42a419482308347012c09e8715002608b41db80cd08e2098209ec715002608b43578531269e19dc38040b58e2a004c11683b7025a1c54009822d0b12012c2388021019a15b438691ab016a039496892d3065242a4394864510c5039615b8157087902d62fd932d02f9029e38a8013034608b2025c13d0042033438a8013045a47a41db80e50a6202140f281d90096029c0c280ae814f04b4010821b0f8a0bcc03a83428097033438a8013045a47a409e80b701ca07641db8531025a07e4025856d03be079401080610c4e1bc437580b50e520a3c19685cd030a029a0fcc715002608b403084591c1d04f60308651027a19e20ecc715002608b42988061077a4dcc9a48e0e81cb1c5400985a90459033638a80130f2a08b2020c30f161d004e11180130ada0764325864501ca194c328828300c216243ca8379025a02dc02086770c4e39442d080b500961bc437b828f244a1dcc39492ed065a1732020c1d90ca2088c1418013025a1e540f2865300c24874020824b0d0210cc04280cd05e600ac8b591e2819b02dc7398d8b1cd6084c65a40a7825a1f14113404183f2088c3ca81d90ca2194c05b8283002604b41bc85890ada192c32280e500c21a04219804b00821ca48bf80a680830764325864501ca018438686a50e4602d402082150199029e196837905ce029c1344227816e092c73c8e751cee362c398845e83f3088c3ca81d90ca2194c141801326e60084096921d010a081c3e2821b02da32c40fc8cc0843702dc6c68cb71d0639ec109c3fb0365081e0c2802083b30d040ec8264827b) (q (ReplayFast.packedGroup 6 0x417c124903e85b70b646af8d3504f635a216cc2d92032088c81042d984fa09fc82f42ad855a35146af82271a690ab6156901904924002156c27f045e40e207ec0fd200608e469c40fd84d203f2155c5b90772103a154d173038242b202ac871019e11dc3e280cf07964dcc72881a900a90a96280843f0209084e29e853f042508061178d2a838b0c0404782a0831b06340df826b03ed01c633a82010ef201c208ec1e10e920abc3148200822f0c2414081ab05560714154839d023a045c34c42799fd63f7c1148fe484af09ac003424d8ac6102409041df9f7a3f141178d188227356c11790348133077c048d177049a4e4c20c825701220f0c089809881230a441b980d701220a2a04cc033005a01de04c828b083206ac13c8007224201da148c29100420e443bf429183be0912147c2450c160082127cd11045e3eda101c249044e342a04dc291051e08a413d8fc080ef034403b8085193101ae097806a80ab19ec04d805480830c2c88f804083f335b413d8d3a83d7326c64e8227193d07366b38d6f047a35320e4c1c91bee378c1138dda839307246ec82291bc1072611e827b1ba9057664e82291935047e69d82251a95042e8099033045e356207ecd49044a355a077c0ef047a089c81140efa0c208a480e40d981de03a464f40678ad212148ea80670aa103560d286c5067d015e6a58d65044e34ea029d199212e196a028c0ad1a81001e0038f0d00ae33840298eb102ba03f478b80511e120364782913701a903f606c8f0500ae33840038f0d03d63bcc12493df1e11036602b8ce1000e3c341118f0f0dda001c0298eb1107e3c5c02b8ce11e1a088c78780d91e12184c13080030cea19dc3798f131e223c5478c82ad0026181431585db0e2e1a1c39889c70be5036602b8ce1000e0924786405380a63c3c02b8ce1000e3c34124877d1e11014e02b8ce1000e3c3431191e30406213c0298f051e2e42940288f0880a7015c0298ce080af001c78680571e1208f411882271e1e000c78382fb1d6d01be2c2886480af1e4c02b800300c6001c78685b70c263c3c13d8f07007a0a941e04057800e3c3410a88671e1d014e003816f1e19001e003806f23c601bc787800719c2095407e400780de3c3c0038ef310da042c7834007800e133c0378f0f0c0603640e48f050dde1bd42968f171e2a1a1c0298eb100ae0b6c36588730d8e073404280f908ea382c21f824f1e0e3c4c11487ef1e11014e29680d900de3c3c27a8f0904523c1c0fc843e800f01bc7878f451e1208a4783912b1e2a175c06c926f0c06072478280c90fc63ac416c86ef1e2e3c6434384df06f61b2c4348873220a014c34f86a1000e124c149811f104e392216cc1c91e0a0b6c43c40d980de036478741c980de3c3c0e480d981b2000a0e4c30300de3c3c0e48f0704523c2489b802283930724181806f007a4a5c01142a588ea01fa0fcc03d08ea438a0e4c06f1e1e00840e48f0904523c1c8b982f48393055c1ea8eb0821708a407ed1371e11036613282371e0e4234784406f80de3c2416c8ce1054a03f400182251e0e072401e852b01b2017404140fd854a01bc78486f7010e03f40108473015a07e207ec2d919c21bdc78282a502ae058c7588e49021600e41cc80f901fa14ac86f42a585b2338417b82a500420bee23a808485f311d401042a58dee0b64670806f1e12000c1128f0722563c542668e4905ee3c1416582a505150bde16c8ce100de3c2437b86f11e0a004c04282f70006089478384cd0fc639240a88eb085ef3c1478c8677010e0dec1c5807285eb058c72442d985b2000c0378f09045e3c1c8b88d9b099a05dc72442d980de08e47844275801a459a037c06f225a1db483c406fa25a3ac430986f70dd61bc478c8f051e2e3c5416c868704ea3c4c338837b045a0bf4037926084eb197c3028731055a1b24193886b05fa226c8b5835f0cca0c5413a42f380660742177c35103560c4c08f869d23c20ad2174c16f02b2336a026c57f00990b7e31f856305be4aec09042e7806a1062172c0ad1db50b7e1a79228859b40b4113900c858b1864310423f8afe198c362823e8583025c0f6818709aa159c1e182450042123c23a84b900490486051863f085100be047802f02421fc203dd13f01764a8443f81f300f502a6199937d01510a7e01e83bf0ad213120dac54103690a467dc8fc3044e3f32147cfb7047a3eca0cac33306520652146cfc31f06077479a42839eee3ee40ee8f2a805f101c017427f87f200ba13ec3fb005d09ee1fb802e80ef01dc017427788da00ba137c463005d09a61fa802e84cb0fcc017426187fe00ba12fc51b005d09561f7802e84930fb4017423d87d600ba11cc3e9005d08de1f3802e84630f94017422f87c600ba114c3e1005d089e1ef802e844b0f740174223880600ba10dc401005d08561fe802e841f113c0fb40cb8196083a073c3f301cd06a628081a8827f0d2c09f420f80e6288a0f9c4fd092107a619782c4839317a487540b5876e02d20ddc5e903dd06ce39392130b25068e39391db0b2506761f8802e831b09dc138840a831344d424284ec82cf1484017415b8e4e48b42c941478d9e13e20a2c20f06ae0dc419e413d8b0a11ba03ac075005d04862ae847c822311ac01740ff82c6055c71f40fd90ba4ca2079c72d0041032600880190105) (ReplayFast.packedGroup 6 0xb1c204863f049a2264104857f03c2460483387f5220a46742e986890d45029606180bb048602a40528477004646cc8bb81b9004e095a061c0bb015201f402c847708ea118406191b3021e0a5a061c409041209ac16f40bb88ea0084230847508ee01f405480bb0066002c1ae40bb86a20bcc2b18409006646cc043849502420c0c1408119108e1fe2054c47708ea008c0108035a36600d2052c37501ae11d4010841f06de0f4c23b807b00fa016401192a101760abc43f8087006a1ba433a867301ee1bbc1d182f50e2e038203ec47700f9016623b805900fb002c116405980fa008c23a805901a20764107407d88ee016423a846100e201f4150407188ea076202cc03300e2016423b802308c20294205840906d202a40c7848f0b06198c44888070ece02f422b81fd015a0bb2054c07105a20472052c47700e2016423082d1045a01f690788830ff60932038c05908ee008c23091770aca08b4119840923050166019847708ea025c1d087050046087c0e88059033e0dd4974834d0b1e036c950817f052e1b04043813506060dfa02cc05900160d3202cc48f11221ea433187db043d01360e68d671ca2089a022cd1d1a4608a41ac4023808a008c23b8475001600cc3a481d5243e074c96780c70042061c02d833f034a4ce41634045804611dc0058025806613c2011c0232366008c1ab804501f602a41cb402388ee002c0128321008a03ec07c802300760f640ca817a804708ec33b8022804b011407c8477001603240129325066606040bd858d2651009623b800b008a0abc04180c7004901260e2801f086a3dea022c4750042016c23b804500160124149831327260c849958d0904e20cfa024d39308ee0114005804906aa0c842648266809311dc01984750042016c005842f030e10d467a804900f6078412c80a4809310d4679822d003e340c339867500e23404286871719be0af46824045806611dc23a80212726061c0df402588ea008423b846100660d940128187034a0b1c00e80ad01aa04c2012c1870066007e0d28663037d00467f482011fc5002e9749177144203340f6800b0022061c3a6828e8023159c019836509aa0334026838f06f206940df8663002211d41298425017a007c0128683050e02c40d3836120d1007e212863702e6195402c80a10c36114c133801f0f4a09ac88c401f841209ac14e4011834a00cc0df8663086e01343e482c7019a0a842048011003e0284056826f08ae388c126401f8c6e069401981bf0cc610dc02687c9058e0b0c2b3835306ca03341c783bb025e099c31386db0232007c401826f081202b422b401f8812065c43e87cb035e1a5c37c850f009202b4137805b236a115c26d8175100900461508409034a00cc0df8663086e01343e482c70586159c1b280cd032e0de412f80b9015a09bc098845710061e1c3fb87cb049a136c05091b70776099c08c816b012608ec0088edf1d32011488e40118e2e159c0b580930842122c80184bd1d11002e51080cd03da159c1a98197006601343e4801f034a0ac416181bf058e1604331848f111a22443c3887d0ece4a0c70986370d2e176c00882a10c7e102431c81f70f960844240848304ce046400540118ace1354026847504a600940618011050e0a6413391f902320bc200fca21019a07b42b38353006601340c382c1051e00841e1848f003e0044244814108ea223414c8f210f0e21f42a3811502f20d14941404da2ee01f4067837102120c04133869d058628842b3870524a20b1c02684090542069c177410986e201ec0998187144200cc03e837100f6091418383c3089a0a2a03ec37100f60de48368a210066494426a831b021204d40a081490266061c1488021078601f423a82530752152c941863705a9052618d807b06ca0a1418081a5037e041c16385830cc6052439f86c10a6620520a4c47b111e1d9405684e2821341b4510803302920a141bc933102120a543b990ab0c3e4c8c006936f03d2172417c86e508190be6299803f0e320be20a4c37902910dc61b880d122ee28821b8c02d22ee03340f641df870e0e2c0ef42079fd20e3410342ef86020b1c13382ef03ed0db675f8ebb04e210d2103cfa907163f1203dc77f0722163c3878207005a025c2ba807a805f016c01742ab851606ac20c4081a50a02040e94041862a0102146c28d05550d9e0568d1c86c708a467381e319f10d6668d8fdd04aa3f821a7cd0b1a1a08a4689434b9f52342412a8fac864f063c0d5825a859b0cfc3a68326833b0d2c166819d046240021a5d04f2032089481c432b865635521a3c3471f69044e0899014844f089c124827f200d089e6a682271a790aae155900c86570cac807424f849e3f021a4d161237d0d1e687822f1f7d0aae816822f1aa50a361468225047234d2146d00104d23512141c283044a0a320f7c1ef0982005e2db82ab002e42e21a1ccc1046e32ea1a0c343068209a41328d2286873f7c68f827d1fd50d0668d821b1fc10cf677482691dad0cae1178269205d06661a3874d03310c8e1918d5e864b1bdc2184323847240e218fc22f1db50c6676b8edd045e3352188c311044a08e469e43119a9a09a480340fd81fa40c46ab822f20210c1682a82691ad10bee132827d1aa50bd617a82fb047a09546af42fb9a8a088c81c42f79a9609f480242f59ad2))) (q (q (ReplayFast.packedGroup 6 0x4f400340f18382001a073c317000d038e1d9800681c3192400340dd8b7a001a06dc4dd000d03562ea800681a3182c00340cf8c0e001a066c217000d0016002800681934ac400340c7a356001a061d197000d02f683c80068177442400340b98b0a001a058c59d000d02a62958006814b14bc00340a18ad2001a04cc589000d024e2388006812316a4003408d8b4e001a045c5a5000d01de2cf800680e315b4003406d8ad6001a027c623069e095413e8fb28093168c00340418c2644dc1678262806b14c4003402da3a2001a013c23704aa3562011c0070a92150c2d280018002008c01380070a6204b42978471016211dc21f8f450f8a2f9c5ed822917bd009e0278023800e008c0008531025a0cd42388397004201d45c681910335008e00380010a6204b42978335016211dc3e28b8d17ce095405c8bde8003001c0008339082e11dc003853126de001c3ee852f08e202c48b980212176009c0b6802d00460c6c8614031800e11c4010402d804e055436f81fb0631009e5cc8b9f04522e5a012c393000d008e6198b95045e30c200eced51db608a4774401b80820c2a005c24f0016080c7d9400b849e080c13f8d0c800f012420f8077005a007c00e80a1036e002c116856706a61c14019801b06ba008c24a840b0786064c0d5811906d6001c09f87b10f6e04e43b4821d02d5006e00d8077005a007c00e80a1036e002c0128427004e00c4155808d083100c601381c3003601240fe80bd00ee00b400f801d014206dc0058025061e00d4140829b04d602340d6825100ee00b400f801b009207f404581430a9601c400580251eba3d7c013830f045a159c1a987a50f4e1e1c3cb806d01ce00c4102406d82f236a40b080f519e500d600d8049011604d4050800b045a0d4c38282dd0f7a1d741048034809301dc01680a1003601b4024800b0d824a8400e82e7003e06dc0128027011a0c9c0d586c504e501b6050801d003601dc016800b045a159c019835d092a072c049840b0f621edc04887bb0ed204642fe816b0326028c20e81d0809301b4050801b009221fc05e8091004e0f3401a4049809218dc03680a1003a006c01381c301220b9c25b826b0412096c11f82728093006c90c806d004e012403b802d003e00cc1b4836b032610ec0f0406d803604d486680bd227e01dc016801f003a02840db800b004a009c04c806d05360bb409d818e8133006c03b802d0066072c09b809880db09ac046820906760c9a013c077005a007c00e80a1036e002c0198026809301dc016801f003a02840db800b00660124013c02706ba001c1358232809301b402440a1a726006a036c7bd0f66006c036809301221f043d4801b272601dc016801f006a121c33f4093803a006c03b802d006612549c9840b012206ac09f406d80ee00b4005822d06a61c140af87b3003a006c01981c70386008c24a93930eba102c048820d0416045a024c01d001601dc016803305c60b840e18022803b46cc00dc00b085e01dc0168033018606fc19f82c30386006c00e8629017607840d2401d801610bc06180a1003601dc0168033003e029402482c7037e0cfc0e182c3003a05940bb8f6101c636c40c6823500da115406a8f98803b002c21780c30142006c03b802d0066007c0528049064206fc19f81c30586024c00e8e62812701241638077005a00cc0df800b067e070c161822d0ace0d4c00f82bb01c6041c093812504b2152c0d281012626024c9f387bc814b202c052404980160cfc1618077005a00cc0df81c3003a3db200dc00b085e030c03b802d006606fc19f81c301420b0c00f80c7262a006c7b68f5b02ca05640b7818d1cba0db467a822b028600e42a5401b801610bc06180a100ee00b40199315083e06fc19f81c30586007c1908289015201243ef801b0db2046c37c86b70601012603b802d0066002c98a858d083e007c33884230dda062415280488037107c3ef86d90df20afc15e801a815301dc01680c70b1a007c005822d0d06115489986f303120c0405481671f2e0672061c077005a002c1168033030e0f0c148827103310286005842f00ee00b400f8033037e0cfc16181c30186107c29680c70602016c0e9811b01920c8437b81bd05121f7c2db80cd020a0f1405040cda26243ac72f8e6504ca3982064ccf522623972061c077005a00cc0df800b067e070c161842f00b602ec0d28749227e125c06e8cf48177002c19f82c7026e03c498940a9a78a01c601e8070814b0f5c967803e81431a0415c80ea813b08946674077830a01da04bc2231f8501de0c5939303160dcc06b8077083101f66b386f719ba055c695407b8622044a029c1d91436014c8bb8a1480a701f451d836b00f6281401083090502076450d8119005a079451c87050ace0d4c2c491971466196c02984390f6204e49c9822113d901f603d8a0500420c2414081d9143600b40f28a390b12465c20f8a3303460ad48fb865a80f707648d98a1a80e3010c08240599fd200840b6816302ae353474f83991dcd008e1ae82810929007e23b80a500fa016404b84750046118403880a1003e1d341c6819f006610240c9820905bd007e04b80a105420934019800b0fea06fc00f81b1059901c623b847500fa159c01180a5066e1c1402c84610e5e01ec01992e9083e124c03881f70542027419f835f037e) (ReplayFast.packedGroup 6 0x3ee86d80f387aa03aa078c127067a09f410d8ed4813b027466640ef84720954774408d8132023205fc0bf04f101c600f8071068d039e00f8125025e08941328fc281ab07d414140bf817e08941328fe681830b24165835b20f502fe7f082371fb902a6036808c80e301c411282691a1901c668582391f65010e09b8d1e801305840b68e7e800701c40018009051a02a4728806d278a010c05f40a9801202a40608239049200d482740c18152000c004902d04c200d419140a9800635140048d5304620c8c038828d0152010c01a93c4815302a40368009017f47e404640a98006002414680711a8a354c1188323006a3942038c009000601c46a28d53046e35a2038c071043608e481f4071a0aa095481640098012024c02d8020808f17a401a80930779002600f80031a8a01c415682f51abe02a437986ed1aee35cc00480bf0d0e18242698fd9278a33b402385e11986127c15386a310be19d48aa915f1ae102fe050800901aa134c0ad40a980e2000c15682f5012606ec079408980ee02c42a8813f0d3616ec1de407180ee007c0018d4500930294024406980ee02c41df83bd001e16ec2dc869b081e04ea024c0ad02b5000e00183ad005a0b6c02480b100ee01a45d0809300df0294061804a80d30f5413e8c8100ee02c400f8068809300b400182fb060900b630982cf0efa02f2001c003009244dc0168f9d03ce3f4a016c08900e2000c03791a7217e003401693c4811301c4001902101f6469a038c00300de012489b80191ef2079c7dd40198b6202e400c80f1001e003485c84b50b6e0ef425980e680df320462585e9054501260018d351ad217a4309804925260f02024c5e91742469c85f800d22ce00b6037842d0091000e0018d3500c6357c10a8d53174200b4004808900e218748df801921720034078407180da10b41a4402d80c6357c10a8d53005a188c038806d226e02a405c80bf0f1902a60ad90cf09ae335a038c623018244dc3c64063814a01c2001c06300b6000a00cc1ef1df1000e11186230006006485581a08033088c10d8003209e02e405f81fb1e95000e10d8021003201c40548fd903f6000a038c03521760f4c2db8274803301dc058842d027e04ec27590bb07a600644f240638c460b641ea862305b2086c80680770162007c6258068800f00840ab816d195e001c71c80ef007e38ea003c02102da055c65781711c7a0c0c03182ff1c86001c71d801f0fde4a240588e411b0e39143a087310716021c5124007804205c40ab8e3d02da32bc003807104ca219c07f400780c600f400340ef846e089407f8eb71c6d01c60ab8e3680bf017c11b82651d11017e74b82251d1d015e73582251cd9009e1a18cbc802f017c01380170242099411b9004802f00fc00b4027802e015c00b805f00e2009c7ec886d1e6e078c7c24027802e01c47ec802700be08dc001886d03c63e32038c05f004e12ec0388017029a03bc11b87e31dc903be01e83d91dd501c674e82371d4d009e00b8035012610fa00bc05f002e045c013807105ee08a412a8d3a804f009c6a5821b206501c601a807080ff04cc938407180e2352c0b08e9d00eb024c8b94071813e09546538071008e05dc663407181260efa02fc01720c2410402f8d6d045e408c0aa81611dde0acc755405fa08200fc82b8225204600f400b90611faa017c75584bb1fb23d448b481dd1f3d017e02f814d1ddd017e01f9057044a1f8c811403f803e021200bc50f04be00b401f801700ea01c4820823101de017c82b40718a1e00b411e827b042a4014819805f807a49bc03f805f0a16164c038815a80eb01d46a5823d1ad901d612482232081005e0b7803f028602e40a48075174e07e400b806d023d052601f850f005a018c2e387dd02ca3aac13d8e928287097c287802d0b2607943934017817200fc2878ba703f2050c05084850f9a154400b85c4828700fc0fc8ef902ca331a08fc42d0aa213ec174407580ea415c1118d5880eb08541308d6c807f00fc0a1811e807f143c0a1803f00ea352c11880931ab101d6287802d04be01d4124816904fe101474e900501aa0e9a0a1c50f00af00b4042403f80ae219c0a1805702de05248288269007e40720a4c02d00ea014c02b876d234e02e433a84a3226e062480e824704c6023c4fe414380ae359408fc77d05d1015e016811f04be02140a1824900ae394406a81b28287352c0b4827f1d3a06ec802411f805a047c0428d64823f40ec117901d03760584754410b8216047c13482392009049600f81251f91050612a823719790466050806d0a01025e04b8118827f028405884af027504f6005877d02a5025e09e8249012d04f6686823d1a2504ee2a8808b00030cbc00041399db2089477640078eee001a09bc163197904ce007862e82634a5401c83790282147a097cfb51f7208dc7d9411182223a8a095c2371dad049e6688ccd04ca3352092cfbf04523ed2090d03320ae08a48094069817a05fc03485e306fa456c277411d830a014a08ccfcd1a2209547e041179aca418412a903a8227061424e41119d2a08a4745403f807e01242d8403f9ca20ef421f83bf0b6e4a4c01f410f822209bc02941099e3612fc0814029805204ac16b40078552001a083c25d000d040614f800680df01bc003406780ce001a07dc737000d03e60da800681ef)) (q (ReplayFast.packedGroup 6 0x3a4015400f816e0264010808b01f214fc05080e3001e0034072816701b23442007d32d020202ac04d80e9039100366508c9f171208f413d8c9d0032326a004c0b9000219d402086290c4e4e8401440078b86177c0a34005803e060c02980a3041d000e04880018002004c006800100061bdc05280350012003c2df8ef9000e0012007c00100210016013814d00090026006800100061bdc01a8008801b0034007808480270084008c06d0119003e00780d10041003e001800d00021bdc0528035092e00cc05380d11e8a1f7c341926b00760264070817d001e0ca419980f5263a04b2007c015029a017a006c00100061bdc07580a51e7a1a02004c0b30d05001e00080030dee00ea002c00f003500060528035016201dc00080050126012a002c01f010a001401a80b1000e024c0344007803e03b405e809304320efa002c031001a007c00186f50dee00d400280070012046c009822f04aa3a3a004c0091d2e32ec13e8e88801305846a484a51a59001e0c2849a800b000c37786f7002e007c00680010dea029418e80050b26004400384a70012053465d4011803e00142c980c900ca052c1759389028a02540568010802733041148cb88023016c65d81771939003600186ef0dee029402180750062005c00f85930022001c00680088023000c0528035025a0c6c9b790c2801b000c37b8075006200d40aa8d431a5a003418d812c801b04d400180b1006a003415d936f06c603b4040400d800604d4066832080133b74667827d1da5001e26f831904aa08a4666400381b60034052802100060044003801300ee00247a281570681004e04680b1002601bc001401380020092008c3d500050026052800321561bac17e90c71e360084043803500ee4dbc08482b7007a053a003c0a5000e469c0014007800600340528035000e03c405880770002012a003c003014a3d12001c011001a002400e8003015a3b4a001c00700060024006801d01fe00dc1c580110dd61bc40438035005e0b941128ee31dca004c03987171dbe19c49668ee10e622d7c0478b56805f00340048003003a021404e4011801a0024001801d006e001c07f809d0dd6008404380a5006a004401c802f061a0e2417e8b3f1676023c760403996a22d64047811b1c6d00de7658ec9044a3b1a017c00d010e0294393802f006a1d7c8ba83250b560c5401b402f80f201ec1c48070803b00bc00e8021001a075c18a8fe2805f00740018021062a081c11282d2803b001c00180090042003400e86f1001a021c01a811502a2073c03c80c10662038200ec09902ae05f403c803700ba44c200ac01d01f601547694007801a000c05f800901d6001c008c039006a4dbc04140078042058c0034003800600240068011002a00bc76382291d9900be0088003004200340aa803f008900560088003003e00347f38fdd04fa021468e40118012007c04380a50e4e00840b68157015a02146674003803e004c04380a50e4e0024010800d0a1e1bc437586750cee4b34042826d000600440b6807c800702b4001873100b6352a001c003002a1c5c02d8d48802b2dac0c88a488013021c004801f004200fc0528727001a005402d80ad1a3a350c0ff804e802b0054004803f010e029400f87270042016c1b340158dd61bc4004803f00ee007c010800d02da19dc00181df0626012402c8d4b1a921a1c06a40098012021400480a5002a02640984015801200840068087006a00bc05f9147002a0c9401b81cf079621541c68856806f39fc73d82251cf900be0048021005e12648a38522805f0024010800d02c6015c8a3802f03e23932017c22503e2393a00ac03707b10026010800d014a01e40048105020600540328163018900260178008808700d405a812c805f003407586eb02161bc407e868700f219c40ef810f01cd002600680eb00f61bc407e8079010e076c00187170086043c00680eb00f61bc407e80030e2e076c03c8021010e002408a838b0c46008401a850f16aa2d74065802e808701c41c48072807b111c13b80ae8037010c667400f81de3b7410d8eda801b02a400080770162029401a800d06f205fc0238069085a03ca006c0a90162007c0528035001a045c9e2400d8152007c058803d006a027c21980631fb2021c052801b0176003c00687630d8502ee0548077014a00d48b38841077e1bec216842b0bb244fc120910c8037060405e80bb019e0cc4221876325ba092c00d834a807b00f43c140a9814a02a404c811101a6045e3b1817d02fe0df410c40d3806a034a054c099022e00d40548e50822f02641bc803b02fd044601a80db0549027604e8ed5063e334204ec09d047209a476940ff82723b9a07dc265044a3b72073c10b00f60cac302873105220d7c44b9155061e1b2206ac7170bb60ddc350910511310156095801c8087335411b8cd08077029401d4027804e039c74b82391d4500ee01d80db004100ee01a803b01aa0acc021831b01f60b143f1805b004e036c02a4043806a03ec162803b05661f8c06d80212792015401380e702da3a0a004c009008503ee01a803b0cf2048c04640f38aa21a3c0f986fa81cf009c0a0821b1d290356052803b006a1d8c069c0db077d00ee07980fb07b2034c01d80db004200cc1ea80e700be058c05f92850fca03541418265046e3c9202fc05f0221) (ReplayFast.packedGroup 4 0x30126008402d8001001e024c010801f000a1c9c12f8007226e216c2f18011048e044a003c093003e003c00287270012000404c80070142022a003c02104be0144010825f0c2a10fc0e4809b023a03a424d808f015a3ff2002c0090002003c04c80930042007c06380c30a7e001c08380050c2a10fc1cc81c901360474074849b02ce023c8be4005801e000400480070132030c063809301be025c0268119035200341c68004800f026406180c7003e03740498021226e001c008800b0a0619ec1ed85ed04260af415f80850889002e00580990126007c05e80ed091a173c996821900ce14240868060802302647d193d50fd5002e19780228013000404c800f0126022c07c80a11ca2004401680f70c2219dc00f8675013218a400480852742002c035824a8023024c000800f0042007c39391a704be0214028400f8126007c007800100a60dcc1cb832f01ae4e4c05b80990042022c07c80a101c61f140428cbf1926059c23f400f86e60e5c19680d70126007c9c980b7019203340438021001e19d43be87e724624cb49c48219025221d4000813d01d207aa007c373072e0cbc19680d70126007c9c980b70192033400783d500260214008815d1941004e1b98397065e03240668093011201fc3dc867a8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27130 : (runProg 6 (evenMask 217) (s27130,get4 s27130 0) p27130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h76 h78 h79 h80 h88 h100 h103 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,Z7736,(R u1 Z3 1)⟩,⟨(R u20 Z1008 20),Z4827,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1837,Z6280,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R Z7030 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3876,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u29 Z1255 29),(R Z4989 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z6656,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7241,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4101 u76 76),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1412,(R Z5542 u100 100),Z1412,Z1412⟩,⟨Z2233,Z6813,Z2233,Z2233⟩,⟨(R (R u124 Z3104 124) u128 128),Z7498,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4563 u100 100),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5801,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2394 45),(R Z6889 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,Z7598,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7754,(R u65 Z29 65)⟩,⟨Z1105,Z4854,Z1105,Z1105⟩,⟨Z1943,(R Z6460 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z7106 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z265 14),(R Z3976 u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1321,(R (R Z5012 u76 76) u100 100),Z1321,Z1321⟩,⟨Z2153,Z6725,Z2153,Z2153⟩,⟨(R Z2968 u60 60),Z7265,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4364,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5620,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2257,Z6832,Z2257,Z2257⟩,⟨Z3183,Z7516,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6012,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u128 128),Z6953,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3534,(R Z7622 u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,Z7785,(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z4889,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,Z6535,Z1973,Z1973⟩,⟨(R Z2756 u56 56),Z7184,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z321 u15 15),Z4024,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1350,(R Z5045 u76 76),Z1350,Z1350⟩,⟨Z2180,Z6758,Z2180,Z2180⟩,⟨Z2999,(R Z7333 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1501 29),Z5700,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6849,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),Z7542,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z936,Z4706,Z936,Z936⟩,⟨(R Z1761 u100 100),Z6108,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2511 113),(R Z6975 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3577,(R Z7653 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,Z7821,(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R Z4966 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,⟨(R u39 Z2801 39),Z7219,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4075 u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1383,(R Z5467 u100 100),Z1383,Z1383⟩,⟨Z2210,(R Z6794 u88 88),Z2210,Z2210⟩,⟨Z3043,Z7366,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z576 16),Z4528,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1552 u78 78),Z5738,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6865,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3327,(R Z7571 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z992 20),(R Z4749 u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1821,Z6204,Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z7002,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,Z7691,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7741,(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),Z4832,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6404 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2589 49),Z7082,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z4993 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z6672 u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2901 49),Z7248,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4114 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,Z5572,Z1416,Z1416⟩,⟨Z2238,(R Z6818 u88 88),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7503 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4570 u100 100),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1624,Z5956,Z1624,Z1624⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6903,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3454,Z7605,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,Z7769,(R u65 Z34 65)⟩,⟨Z1114,(R Z4861 u100 100),Z1114,Z1114⟩,⟨Z1948,(R Z6476 u88 88),Z1948,Z1948⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7113 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z277,Z3995,Z277,Z277⟩,⟨Z1328,(R (R Z5019 u76 76) u100 100),Z1328,Z1328⟩,⟨Z2158,(R Z6730 u128 128),Z2158,Z2158⟩,⟨(R u124 Z2976 124),Z7276,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4402,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),Z5645,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2268 u60 60),Z6836,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3207 u128 128),Z7524,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6959 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3540,(R Z7634 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R Z7793 u128 128),(R u65 Z71 65)⟩,⟨Z1155,Z4903,Z1155,Z1155⟩,⟨(R u39 Z1978 39),Z6548,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2764 120),(R Z7203 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4031,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R Z5056 u76 76),Z1356,Z1356⟩,⟨Z2186,(R Z6767 u88 88),Z2186,Z2186⟩,⟨(R Z3021 u60 60),Z7344,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1505 29),(R Z5711 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z6853,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z7546,Z3263,Z3263⟩⟩,⟨⟨Z953,Z4730,Z953,Z953⟩,⟨(R u39 Z1770 39),Z6132,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2516 113),(R Z6980 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,(R Z7661 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3852,(R Z7848 u128 128),(R u65 Z127 65)⟩,⟨Z1200,(R Z4970 u76 76),Z1200,Z1200⟩,⟨(R u39 Z2035 39),(R Z6600 u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2818 120),(R Z7226 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4080 u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨Z2215,Z6798,Z2215,Z2215⟩,⟨(R u124 Z3082 124),Z7371,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z580,Z4533,Z580,Z580⟩,⟨(R u29 Z1564 29),Z5746,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6869,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,(R (R Z7577 u88 88) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z996 20),Z4802,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1825,Z6220,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z7006,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,(R Z7704 u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7745,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4838,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z7086,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3884,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1304,(R Z5001 u76 76),Z1304,Z1304⟩,⟨Z2133,Z6713,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z7254,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4119 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),(R Z5588 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2243,(R Z6822 u88 88),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7507 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4584 u100 100),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5980,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2435,Z6911,Z2435,Z2435⟩,⟨Z3496,Z7612,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7773,(R u1 Z42 1)⟩,⟨Z1120,(R Z4867 u100 100),Z1120,Z1120⟩,⟨Z1957,Z6496,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z7165,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z4008,Z292,Z292⟩,⟨Z1333,(R Z5024 u76 76),Z1333,Z1333⟩,⟨Z2166,Z6750,Z2166,Z2166⟩,⟨(R u124 Z2985 124),(R Z7308 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4426,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2280 124),Z6841,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3216,Z7531,Z3216,Z3216⟩⟩,⟨⟨Z926,Z4672,Z926,Z926⟩,⟨Z1733,Z6064,Z1733,Z1733⟩,⟨(R u49 Z2496 49),Z6964,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3563,(R (R Z7642 u88 88) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,Z7801,(R u1 Z92 1)⟩,⟨Z1169,(R Z4955 u76 76),Z1169,Z1169⟩,⟨(R u39 Z1987 39),Z6564,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2774 120),Z7207,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,⟨Z1360,Z5443,Z1360,Z1360⟩,⟨Z2191,Z6771,Z2191,Z2191⟩,⟨(R u124 Z3029 124),(R Z7352 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z568,(R Z4514 u100 100),Z568,Z568⟩,⟨(R u29 Z1509 29),Z5719,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6857,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3280,Z7555,Z3280,Z3280⟩⟩,⟨⟨Z980,(R Z4738 u76 76),Z980,Z980⟩,⟨Z1811,Z6152,Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6988,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R (R Z7672 u88 88) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3856,Z141,Z141⟩,⟨(R u20 Z1206 20),(R Z4977 u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 Z2070 120),Z6616,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),(R Z7231 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,(R Z4086 u76 76),Z372,Z372⟩,⟨Z1395,Z5502,Z1395,Z1395⟩,⟨Z2222,(R Z6805 u128 128),Z2222,Z2222⟩,⟨(R u124 Z3092 124),Z7390,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4546,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1581 93),(R Z5772 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z6874,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3355,(R Z7587 u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u20 Z1000 20),Z4807,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1829,Z6240,Z1829,Z1829⟩,⟨(R u113 Z2555 113),Z7013,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3653,(R Z7722 u128 128),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7749,(R u65 Z25 65)⟩,⟨Z1091,(R Z4849 u100 100),Z1091,Z1091⟩,⟨Z1936,Z6436,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z7092,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3888,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1311,(R Z5006 u76 76),Z1311,Z1311⟩,⟨Z2146,(R Z6719 u88 88),Z2146,Z2146⟩,⟨Z2953,Z7260,Z2953,Z2953⟩⟩,⟨⟨(R u14 Z471 14),Z4326,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1440,(R Z5610 u100 100),Z1440,Z1440⟩,⟨Z2249,(R (R Z6828 u88 88) u128 128),Z2249,Z2249⟩,⟨Z3176,(R (R Z7511 u88 88) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4599,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5996,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u16 Z2455 16),Z6946,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3527,Z7616,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7777,(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z4874,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,⟨Z2742,Z7179,Z2742,Z2742⟩⟩,⟨⟨(R Z298 u78 78),Z4015,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1345,(R Z5037 u76 76),Z1345,Z1345⟩,⟨Z2176,Z6754,Z2176,Z2176⟩,⟨Z2989,(R Z7320 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z534 u15 15),Z4450,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1495 93),(R Z5670 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6845,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3233,(R Z7538 u128 128),Z3233,Z3233⟩⟩,⟨⟨(R Z931 u84 84),Z4691,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1755,Z6076,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6971 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,(R Z7646 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z7807 u128 128),(R u1 Z103 1)⟩,⟨Z1190,(R Z4960 u76 76),Z1190,Z1190⟩,⟨(R u39 Z1999 39),Z6576,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2778,(R Z7214 u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z358 16),(R Z4066 u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨Z2203,Z6775,Z2203,Z2203⟩,⟨(R u124 Z3033 124),(R Z7361 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4519,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1530 93),Z5732,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6861,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,(R Z7566 u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z986 u84 84),(R Z4742 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1815 u100 100),Z6192,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2525 49),Z6994,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R Z7680 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3868,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1213 20),(R (R Z4981 u76 76) u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7237 u88 88) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z386,(R Z4095 u76 76),Z386,Z386⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨Z2229,Z6809,Z2229,Z2229⟩,⟨(R (R u124 Z3099 124) u128 128),Z7493,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4551,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5781 u100 100),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2383 45),(R Z6880 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,Z7592,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z1004 20),Z4815,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1833,Z6256,Z1833,Z1833⟩,⟨Z2574,Z7022,Z2574,Z2574⟩,⟨Z3674,(R Z7731 u128 128),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,Z7738,(R u1 Z5 1)⟩,⟨(R u20 Z1009 20),(R Z4828 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1838,Z6284,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z7031,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3877,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u29 Z1266 29),(R Z4990 u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2096 45),Z6660,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7242,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4102 u76 76),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1413,(R Z5544 u100 100),Z1413,Z1413⟩,⟨Z2235,Z6814,Z2235,Z2235⟩,⟨Z3105,(R Z7500 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4564 u100 100),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1606,Z5809,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6893,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3434,Z7599,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z7757,(R u65 Z30 65)⟩,⟨Z1107,Z4857,Z1107,Z1107⟩,⟨Z1945,(R Z6464 u88 88),Z1945,Z1945⟩,⟨Z2628,(R Z7110 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z267 14),Z3990,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1322,(R (R Z5014 u76 76) u100 100),Z1322,Z1322⟩,⟨Z2154,Z6726,Z2154,Z2154⟩,⟨(R Z2970 u60 60),Z7266,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z483,Z4368,Z483,Z483⟩,⟨(R u29 Z1473 29),Z5632,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2260,Z6833,Z2260,Z2260⟩,⟨Z3202,(R Z7521 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2483 u80 80),Z6954,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3536,Z7625,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R Z7786 u128 128),(R u65 Z68 65)⟩,⟨Z1148,Z4892,Z1148,Z1148⟩,⟨Z1974,Z6536,Z1974,Z1974⟩,⟨(R Z2757 u56 56),Z7186,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u79 Z328 79),Z4027,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1353,(R Z5046 u76 76),Z1353,Z1353⟩,⟨Z2183,Z6759,Z2183,Z2183⟩,⟨Z3011,(R Z7336 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u79 Z551 79),Z4471,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1502 29),Z5701,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6850,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3259 u128 128),Z7543,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4707,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1762 u100 100),Z6120,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2512 113),(R Z6976 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,(R Z7654 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,Z7825,(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R Z4967 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2031 39),Z6592,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2807 39),Z7220,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4077 u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1384,(R Z5468 u100 100),Z1384,Z1384⟩,⟨Z2211,Z6795,Z2211,Z2211⟩,⟨Z3051,Z7367,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z577 16),Z4530,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1554 29),Z5741,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6866,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,(R Z7572 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u20 Z993 20),(R Z4750 u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1822,Z6208,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z7003,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R Z7696 u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,Z7742,(R u1 Z18 1)⟩,⟨(R u29 Z1050 29),Z4833,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z6412,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R Z7083 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z4996 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6676,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z7249,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4115 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1418 20),Z5579,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2239,(R Z6819 u88 88),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7504 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4572 u100 100),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u16 Z1625 16),Z5960,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2420 109),(R Z6905 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3455,Z7606,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7770,Z35⟩,⟨Z1116,(R Z4862 u100 100),Z1116,Z1116⟩,⟨Z1950,(R Z6480 u88 88),Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R (R Z7117 u88 88) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,Z3998,Z285,Z285⟩,⟨Z1329,(R (R Z5020 u76 76) u100 100),Z1329,Z1329⟩,⟨Z2159,Z6738,Z2159,Z2159⟩,⟨Z2978,Z7281,Z2978,Z2978⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4403,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),Z5646,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R Z6838 u128 128),Z2269,Z2269⟩,⟨(R Z3208 u128 128),Z7525,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4667,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6961,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3542,(R Z7635 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R Z7795 u128 128),Z87⟩,⟨Z1158,(R Z4952 u76 76),Z1158,Z1158⟩,⟨(R u39 Z1981 39),Z6552,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2771 120),Z7204,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨Z2187,Z6768,Z2187,Z2187⟩,⟨(R Z3023 u60 60),Z7345,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4495,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5712 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2322 109),Z6854,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3267,Z7547,Z3267,Z3267⟩⟩,⟨⟨Z954,Z4732,Z954,Z954⟩,⟨(R u39 Z1782 39),Z6136,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2517 113),(R (R Z6981 u88 88) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3593,(R (R Z7666 u88 88) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3853,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1202 20),(R Z4972 u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2037 39),Z6604,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2820 120),(R Z7228 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4082 u76 76) u100 100),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨Z2217,Z6799,Z2217,Z2217⟩,⟨(R u124 Z3086 124),Z7375,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z581,Z4534,Z581,Z581⟩,⟨(R u29 Z1566 29),Z5752,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6871,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7578,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z997 20),(R Z4803 u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1826,Z6224,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z7008 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,Z7706,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7746,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z4839 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,Z6424,Z1925,Z1925⟩,⟨(R u113 Z2604 113),Z7087,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1307,(R (R Z5002 u76 76) u100 100),Z1307,Z1307⟩,⟨Z2136,Z6714,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z7255,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4120 u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u20 Z1427 20),Z5593,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2244,(R Z6823 u88 88),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7508 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4587 u100 100),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5984 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u16 Z2445 16),Z6913,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3503,Z7613,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7774,(R u1 Z44 1)⟩,⟨Z1138,Z4869,Z1138,Z1138⟩,⟨Z1962,Z6500,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z7176 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4010 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1335,(R Z5027 u76 76),Z1335,Z1335⟩,⟨Z2170,Z6751,Z2170,Z2170⟩,⟨(R u124 Z2986 124),Z7311,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4427,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),(R Z5665 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6842,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3228,Z7532,Z3228,Z3228⟩⟩,⟨⟨Z927,Z4675,Z927,Z927⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨(R u49 Z2499 49),Z6966,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3564,(R Z7643 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R Z7802 u128 128),(R u1 Z99 1)⟩,⟨Z1170,(R (R Z4956 u76 76) u100 100),Z1170,Z1170⟩,⟨(R u39 Z1989 39),(R Z6568 u128 128),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2775 120),Z7208,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,⟨Z1362,Z5449,Z1362,Z1362⟩,⟨Z2197,Z6772,Z2197,Z2197⟩,⟨(R u124 Z3030 124),Z7353,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z569,(R Z4515 u100 100),Z569,Z569⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5720,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2329,Z6858,Z2329,Z2329⟩,⟨(R (R Z3286 u56 56) u60 60),(R Z7556 u128 128),(R (R Z3286 u56 56) u60 60),(R (R Z3286 u56 56) u60 60)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4739 u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6156,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2522,(R Z6991 u128 128),Z2522,Z2522⟩,⟨Z3613,(R Z7673 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3857,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1207 20),(R Z4978 u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2071,Z6620,Z2071,Z2071⟩,⟨(R u120 Z2869 120),(R Z7232 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4087 u76 76),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1402,Z5516,Z1402,Z1402⟩,⟨Z2223,(R Z6806 u88 88),Z2223,Z2223⟩,⟨(R u124 Z3093 124),(R Z7489 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z585,Z4547,Z585,Z585⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5773 u100 100),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2363 109),Z6875,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z7588,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1001 20),Z4808,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1830,Z6244,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z7014,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3656,Z7725,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,Z7751,(R u65 Z26 65)⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z7093,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3889,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1315,(R Z5007 u76 76),Z1315,Z1315⟩,⟨Z2150,Z6721,Z2150,Z2150⟩,⟨Z2964,Z7262,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z472 14),(R Z4332 u100 100),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u124 Z1443 124),(R Z5612 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2251,Z6829,Z2251,Z2251⟩,⟨Z3180,Z7513,Z3180,Z3180⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4603,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6000,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2456,(R Z6947 u88 88),Z2456,Z2456⟩,⟨Z3528,(R Z7617 u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7780,(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z4875,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,Z6520,Z1970,Z1970⟩,⟨Z2743,Z7180,Z2743,Z2743⟩⟩,⟨⟨(R Z299 u78 78),Z4016,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,(R Z5040 u76 76),Z1347,Z1347⟩,⟨Z2177,Z6755,Z2177,Z2177⟩,⟨Z2991,Z7321,Z2991,Z2991⟩⟩,⟨⟨(R Z535 u15 15),Z4451,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u93 Z1497 93),Z5674,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6846,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3234,Z7539,Z3234,Z3234⟩⟩,⟨⟨(R Z932 u84 84),Z4702,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,Z6080,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6972 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z7647 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7810,(R u1 Z104 1)⟩,⟨Z1192,(R Z4961 u76 76),Z1192,Z1192⟩,⟨(R u39 Z2000 39),Z6579,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2780,(R Z7215 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z359,(R Z4067 u76 76),Z359,Z359⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨Z2205,Z6777,Z2205,Z2205⟩,⟨(R u124 Z3034 124),Z7362,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z573,Z4520,Z573,Z573⟩,⟨(R u93 Z1531 93),Z5733,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6862 u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3324,(R Z7567 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z988,(R Z4744 u76 76),Z988,Z988⟩,⟨(R Z1817 u103 103),Z6196,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),Z6995,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,(R (R Z7684 u88 88) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨(R u20 Z1218 20),(R Z4982 u76 76),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u45 Z2084 45),Z6644,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7238,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z392,(R Z4098 u76 76),Z392,Z392⟩,⟨Z1409,(R Z5532 u100 100),Z1409,Z1409⟩,⟨Z2230,Z6810,Z2230,Z2230⟩,⟨(R (R u124 Z3100 124) u128 128),Z7494,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4552,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1592 93),(R Z5782 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6882 u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4816 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,⟨Z2575,Z7024,Z2575,Z2575⟩,⟨Z3675,Z7733,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,Z7739,(R u1 Z6 1)⟩,⟨(R u20 Z1014 20),Z4829,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1840,Z6288,Z1840,Z1840⟩,⟨(R u49 Z2586 49),Z7039,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3878,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1281 93),(R Z4991 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6664,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z7243,Z2893,Z2893⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4103 u76 76),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1414,(R Z5546 u100 100),Z1414,Z1414⟩,⟨Z2236,Z6815,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7501 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4567 u100 100),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u16 Z1616 16),Z5810,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u109 Z2409 109),Z6895,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,Z7603,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7758 u128 128),(R u65 Z31 65)⟩,⟨Z1108,Z4858,Z1108,Z1108⟩,⟨Z1946,(R Z6468 u88 88),Z1946,Z1946⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7111 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z270,Z3991,Z270,Z270⟩,⟨Z1323,(R (R Z5015 u76 76) u100 100),Z1323,Z1323⟩,⟨Z2156,Z6728,Z2156,Z2156⟩,⟨(R u124 Z2973 124),Z7269,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z495,Z4378,Z495,Z495⟩,⟨(R u29 Z1477 29),Z5633,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2266 u60 60),Z6834,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3205 u128 128),Z7522,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6956,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3538,(R Z7629 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7789,(R u65 Z69 65)⟩,⟨Z1153,Z4896,Z1153,Z1153⟩,⟨Z1975,Z6540,Z1975,Z1975⟩,⟨(R u120 Z2762 120),(R Z7187 u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z329,Z4028,Z329,Z329⟩,⟨Z1354,(R Z5049 u76 76),Z1354,Z1354⟩,⟨Z2184,Z6761,Z2184,Z2184⟩,⟨Z3018,(R Z7341 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4472,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5708 u100 100),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2318 109),Z6851,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3260 u128 128),Z7544,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z944 20),Z4708,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1763,(R Z6124 u88 88),Z1763,Z1763⟩,⟨(R u113 Z2513 113),(R Z6977 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,(R (R Z7659 u88 88) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,Z7835,(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),(R Z4968 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2032 39),Z6596,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2815 120),Z7221,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z365,(R Z4078 u76 76),Z365,Z365⟩,⟨Z1385,(R Z5472 u100 100),Z1385,Z1385⟩,⟨Z2212,Z6796,Z2212,Z2212⟩,⟨(R u124 Z3080 124),Z7368,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4531,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1555 29),Z5742,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6867,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3333,(R Z7575 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z994 20),Z4799,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1823,Z6211,Z1823,Z1823⟩,⟨(R u113 Z2549 113),Z7004,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,Z7697,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7743,(R u65 Z19 65)⟩,⟨(R u29 Z1051 29),Z4836,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1906 109),Z6415,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z7084,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z4997 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6684,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z7250,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4116 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z5580,Z1419,Z1419⟩,⟨Z2240,(R Z6820 u88 88),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7505 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4582 u100 100),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u16 Z1626 16),Z5964,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6906,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3456,Z7610,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7771,(R u1 Z36 1)⟩,⟨Z1117,(R Z4863 u100 100),Z1117,Z1117⟩,⟨Z1951,(R Z6484 u88 88),Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R Z7127 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,Z4006,Z286,Z286⟩,⟨Z1330,(R Z5022 u76 76),Z1330,Z1330⟩,⟨Z2161,Z6739,Z2161,Z2161⟩,⟨(R u124 Z2983 124),Z7285,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4404,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5653 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2271 124),Z6839,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3209,Z7528,Z3209,Z3209⟩⟩,⟨⟨(R u20 Z896 20),Z4668,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6962,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3543,(R Z7637 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7797,Z88⟩,⟨Z1160,(R Z4953 u76 76),Z1160,Z1160⟩,⟨(R u39 Z1983 39),Z6556,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2772 120),Z7205,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4043,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨Z2188,Z6769,Z2188,Z2188⟩,⟨(R u124 Z3026 124),Z7347,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4496,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R Z5715 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R Z6855 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3268,(R Z7551 u128 128),Z3268,Z3268⟩⟩,⟨⟨Z962,(R Z4736 u76 76),Z962,Z962⟩,⟨(R u39 Z1783 39),Z6140,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2518 113),Z6984,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,(R Z7667 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,(R Z4973 u76 76),Z1203,Z1203⟩,⟨Z2043,Z6608,Z2043,Z2043⟩,⟨(R u120 Z2822 120),(R Z7229 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z369,(R (R Z4083 u76 76) u100 100),Z369,Z369⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,⟨(R u124 Z3087 124),(R Z7376 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4535,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1568 29),(R Z5760 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),Z6872,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z998 20),Z4804,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1827,(R Z6231 u128 128),Z1827,Z1827⟩,⟨(R u113 Z2553 113),Z7010,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,(R Z7711 u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R Z7747 u128 128),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4840,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1927,Z6428,Z1927,Z1927⟩,⟨(R u113 Z2605 113),Z7088,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3886,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1309,(R Z5003 u76 76),Z1309,Z1309⟩,⟨Z2144,Z6717,Z2144,Z2144⟩,⟨Z2942,Z7257,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨(R u20 Z1430 20),Z5601,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2246,(R Z6824 u88 88),Z2246,Z2246⟩,⟨Z3158,(R Z7509 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z796 16),(R Z4588 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5988,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u16 Z2453 16),(R Z6916 u128 128),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3506,Z7614,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7775 u128 128),(R u1 Z45 1)⟩,⟨Z1140,Z4870,Z1140,Z1140⟩,⟨Z1963,Z6504,Z1963,Z1963⟩,⟨Z2731,Z7177,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),(R Z4011 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R Z5028 u76 76),Z1341,Z1341⟩,⟨Z2171,(R Z6752 u88 88),Z2171,Z2171⟩,⟨(R u124 Z2987 124),Z7312,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,(R Z4430 u100 100),Z512,Z512⟩,⟨(R u93 Z1492 93),(R Z5666 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3229,Z7533,Z3229,Z3229⟩⟩,⟨⟨Z928,Z4676,Z928,Z928⟩,⟨Z1736,Z6071,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6968,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7644 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3814,Z7803,(R u1 Z101 1)⟩,⟨Z1172,(R Z4957 u76 76),Z1172,Z1172⟩,⟨(R u39 Z1996 39),Z6572,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2776 120),Z7209,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4062 u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,⟨(R u124 Z3031 124),Z7354,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4516 u100 100),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1527 93),Z5723,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6859,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7559,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4740 u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6164,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2523 49),Z6992,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,(R Z7676 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z1209,(R Z4979 u76 76),Z1209,Z1209⟩,⟨(R u120 Z2072 120),Z6624,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2872 120),(R Z7234 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z380,(R Z4088 u76 76),Z380,Z380⟩,⟨Z1406,Z5526,Z1406,Z1406⟩,⟨Z2224,Z6807,Z2224,Z2224⟩,⟨(R u124 Z3094 124),Z7490,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z589,Z4548,Z589,Z589⟩,⟨(R u93 Z1583 93),(R Z5774 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2381 u78 78),Z6876,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3373,Z7590,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1002 20),Z4811,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1831,(R Z6248 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2557 113),(R Z7015 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,(R Z7726 u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7752,(R u65 Z27 65)⟩,⟨Z1098,Z4852,Z1098,Z1098⟩,⟨Z1940,(R Z6452 u88 88),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z7095 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,(R Z3974 u76 76),Z263,Z263⟩,⟨Z1316,(R Z5010 u76 76),Z1316,Z1316⟩,⟨Z2151,Z6722,Z2151,Z2151⟩,⟨Z2965,Z7263,Z2965,Z2965⟩⟩,⟨⟨Z473,Z4350,Z473,Z473⟩,⟨(R u124 Z1446 124),(R Z5616 u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2253,Z6830,Z2253,Z2253⟩,⟨Z3181,Z7514,Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6004,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,Z6949,Z2466,Z2466⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7781 u128 128),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z4883,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z6524,Z1971,Z1971⟩,⟨Z2751,Z7181,Z2751,Z2751⟩⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,⟨Z1348,(R Z5041 u76 76),Z1348,Z1348⟩,⟨Z2178,Z6756,Z2178,Z2178⟩,⟨Z2992,Z7323,Z2992,Z2992⟩⟩,⟨⟨Z536,Z4452,Z536,Z536⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5675,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2313 109),(R Z6847 u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3235,Z7540,Z3235,Z3235⟩⟩,⟨⟨(R Z933 u84 84),Z4703,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u100 100),Z6088,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2509 113),(R Z6973 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,(R (R Z7651 u88 88) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R Z7811 u128 128),(R u65 Z115 65)⟩,⟨Z1193,(R Z4964 u76 76),Z1193,Z1193⟩,⟨(R u39 Z2001 39),Z6580,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,Z7216,Z2785,Z2785⟩⟩,⟨⟨Z360,(R Z4070 u76 76),Z360,Z360⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨Z2206,(R Z6778 u128 128),Z2206,Z2206⟩,⟨(R u124 Z3035 124),Z7364,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z574,Z4526,Z574,Z574⟩,⟨(R u93 Z1533 93),Z5736,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6863,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R Z7568 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u20 Z990 20),(R Z4745 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1819,Z6199,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z6997,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,Z7688,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3874,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1225 u56 56),(R Z4985 u76 76),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 Z2089 45),Z6648,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7239,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4099 u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,Z5537,Z1410,Z1410⟩,⟨Z2231,Z6811,Z2231,Z2231⟩,⟨(R u124 Z3102 124),Z7495,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4556 u100 100),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5788 u100 100),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2385 45),Z6887,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3422,Z7594,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z1006 20),Z4819,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1835,Z6268,Z1835,Z1835⟩,⟨(R u49 Z2576 49),(R Z7026 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,Z7734,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z7740 u128 128),(R u1 Z9 1)⟩,⟨Z1042,Z4831,Z1042,Z1042⟩,⟨Z1844,Z6367,Z1844,Z1844⟩,⟨(R u49 Z2587 49),Z7054,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3879,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1286 93),(R (R Z4992 u76 76) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6668,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z7247 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,(R Z4104 u76 76),Z406,Z406⟩,⟨(R u20 Z1415 20),Z5554,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2237,(R Z6817 u128 128),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7502 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4568 u100 100),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u16 Z1623 16),Z5868,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2411 109),Z6901,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3452,(R Z7604 u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7761,(R u65 Z32 65)⟩,⟨Z1111,(R Z4859 u100 100),Z1111,Z1111⟩,⟨Z1947,(R Z6472 u88 88),Z1947,Z1947⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7112 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z276,Z3992,Z276,Z276⟩,⟨Z1327,(R (R Z5016 u76 76) u100 100),Z1327,Z1327⟩,⟨Z2157,Z6729,Z2157,Z2157⟩,⟨(R u124 Z2975 124),Z7270,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z505,Z4399,Z505,Z505⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5638,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2267 u60 60),Z6835,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3206 u128 128),Z7523,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6024,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6958 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3539,(R Z7633 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7790 u128 128),(R u65 Z70 65)⟩,⟨Z1154,Z4897,Z1154,Z1154⟩,⟨Z1976,Z6544,Z1976,Z1976⟩,⟨(R u120 Z2763 120),Z7202,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R Z5050 u76 76),Z1355,Z1355⟩,⟨Z2185,Z6762,Z2185,Z2185⟩,⟨(R Z3020 u60 60),Z7343,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u79 Z556 79),Z4487,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1504 29),(R Z5710 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z6852,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3261 u128 128),(R Z7545 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z945 20),Z4729,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R Z6979 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R Z7660 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,Z7844,(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R (R Z4969 u76 76) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2034 39),(R Z6599 u128 128),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2817 120),Z7224,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z366,(R Z4079 u76 76),Z366,Z366⟩,⟨Z1386,Z5474,Z1386,Z1386⟩,⟨Z2214,Z6797,Z2214,Z2214⟩,⟨(R u124 Z3081 124),(R Z7369 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z579,Z4532,Z579,Z579⟩,⟨(R u29 Z1557 29),Z5745,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6868 u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3335,(R Z7576 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z995 20),Z4800,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1824,Z6212,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z7005,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7699,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7744,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4837,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z6416,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),Z7085,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5000 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z6708 u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z7251,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4118 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1421 20),Z5587,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2242,(R Z6821 u88 88),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7506 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4583 u100 100),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1628,Z5968,Z1628,Z1628⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6909,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3458,(R Z7611 u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7772,(R u1 Z39 1)⟩,⟨Z1119,(R Z4866 u100 100),Z1119,Z1119⟩,⟨Z1956,(R Z6488 u88 88),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,Z4007,Z289,Z289⟩,⟨Z1332,(R Z5023 u76 76),Z1332,Z1332⟩,⟨Z2164,Z6748,Z2164,Z2164⟩,⟨(R u124 Z2984 124),(R Z7291 u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4414,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),Z5654,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2274 124),Z6840,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3211,(R Z7530 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z908,Z4671,Z908,Z908⟩,⟨Z1723,(R Z6056 u88 88),Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z6963,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,(R Z7641 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,Z7798,(R u1 Z90 1)⟩,⟨Z1167,(R Z4954 u76 76),Z1167,Z1167⟩,⟨(R u39 Z1984 39),Z6560,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2773 120),Z7206,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4044,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨(R u124 Z3028 124),Z7349,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z567,Z4506,Z567,Z567⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5716 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2325 109),Z6856,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3274,Z7552,Z3274,Z3274⟩⟩,⟨⟨Z979,(R Z4737 u76 76),Z979,Z979⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6986,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R Z7669 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1204,(R Z4974 u76 76),Z1204,Z1204⟩,⟨(R Z2056 u56 56),Z6612,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2839 u103 103),(R Z7230 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4084 u76 76) u100 100),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1394,Z5501,Z1394,Z1394⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨(R u124 Z3088 124),Z7386,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4536,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1580 93),(R Z5768 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R Z6873 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z999 20),Z4806,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1828,(R Z6232 u128 128),Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z7012,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,(R Z7717 u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7748,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4844,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z6432,Z1930,Z1930⟩,⟨(R u113 Z2612 113),Z7089,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3887,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1310,(R Z5005 u76 76),Z1310,Z1310⟩,⟨Z2145,Z6718,Z2145,Z2145⟩,⟨Z2946,Z7259,Z2946,Z2946⟩⟩,⟨⟨Z462,Z4318,Z462,Z462⟩,⟨(R Z1436 u60 60),Z5603,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2247,(R Z6826 u88 88),Z2247,Z2247⟩,⟨Z3169,(R Z7510 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z797 16),Z4596,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5992,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u16 Z2454 16),(R Z6920 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3510,Z7615,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7776,(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z4871,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z6508,Z1967,Z1967⟩,⟨Z2734,Z7178,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),(R Z4012 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1344,(R Z5036 u76 76),Z1344,Z1344⟩,⟨Z2175,Z6753,Z2175,Z2175⟩,⟨(R u124 Z2988 124),Z7313,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z522,Z4442,Z522,Z522⟩,⟨(R u93 Z1493 93),(R Z5667 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z6844,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3232,Z7537,Z3232,Z3232⟩⟩,⟨⟨(R Z930 u84 84),Z4688,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1737,Z6072,Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z6970 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,(R Z7645 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,Z7806,(R u1 Z102 1)⟩,⟨Z1187,(R Z4959 u76 76),Z1187,Z1187⟩,⟨(R u39 Z1998 39),Z6575,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2777,Z7212,Z2777,Z2777⟩⟩,⟨⟨Z356,(R Z4064 u76 76),Z356,Z356⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2199,Z6774,Z2199,Z2199⟩,⟨(R u124 Z3032 124),Z7356,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4518,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1528 93),Z5724,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6860,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3290 u56 56) u60 60),(R Z7560 u128 128),(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4741 u76 76) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6188 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2524 49),Z6993,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R (R Z7677 u88 88) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3866,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1212 20),(R Z4980 u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 Z2076 120),(R Z6628 u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2878 120),(R Z7236 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z383,(R Z4094 u76 76),Z383,Z383⟩,⟨Z1407,Z5527,Z1407,Z1407⟩,⟨Z2225,Z6808,Z2225,Z2225⟩,⟨(R u124 Z3098 124),Z7492,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4550,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1590 93),(R Z5778 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,(R Z6877 u128 128),Z2382,Z2382⟩,⟨Z3375,Z7591,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1003 20),Z4812,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1832,Z6252,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z7016,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,(R Z7729 u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7753 u128 128),(R u65 Z28 65)⟩,⟨Z1099,Z4853,Z1099,Z1099⟩,⟨Z1941,(R Z6456 u88 88),Z1941,Z1941⟩,⟨(R u113 Z2616 113),Z7100,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z264 14),(R Z3975 u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1317,(R Z5011 u76 76),Z1317,Z1317⟩,⟨Z2152,Z6724,Z2152,Z2152⟩,⟨(R Z2967 u60 60),(R Z7264 u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z475,Z4352,Z475,Z475⟩,⟨(R u124 Z1452 124),Z5618,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2255,Z6831,Z2255,Z2255⟩,⟨Z3182,Z7515,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4615,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,Z6950,Z2472,Z2472⟩,⟨Z3533,Z7621,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7782,(R u65 Z66 65)⟩,⟨Z1146,Z4884,Z1146,Z1146⟩,⟨Z1972,(R Z6532 u128 128),Z1972,Z1972⟩,⟨Z2754,Z7182,Z2754,Z2754⟩⟩,⟨⟨(R u39 Z310 39),Z4023,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1349,(R Z5042 u76 76),Z1349,Z1349⟩,⟨Z2179,Z6757,Z2179,Z2179⟩,⟨Z2997,(R Z7332 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z537 u15 15),Z4462,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1500,Z5687,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z7541,Z3237,Z3237⟩⟩,⟨⟨Z934,Z4704,Z934,Z934⟩,⟨(R Z1760 u100 100),(R Z6099 u128 128),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2510 113),(R Z6974 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,(R Z7652 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,Z7818,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R Z4965 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2003 39),Z6584,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2787,Z7217,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z361 16),(R Z4074 u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1382,(R Z5464 u100 100),Z1382,Z1382⟩,⟨Z2209,Z6793,Z2209,Z2209⟩,⟨Z3038,Z7365,Z3038,Z3038⟩⟩,⟨⟨Z575,Z4527,Z575,Z575⟩,⟨(R u93 Z1535 93),Z5737,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z6864,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,(R Z7570 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z991 20),(R Z4746 u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1820,Z6200,Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R Z7000 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,Z7689,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3875,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1254,(R Z4986 u76 76),Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R Z6652 u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7240,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4100 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1411,Z5540,Z1411,Z1411⟩,⟨Z2232,Z6812,Z2232,Z2232⟩,⟨(R (R u124 Z3103 124) u128 128),Z7496,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4562 u100 100),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1594 93),Z5800,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6888,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,(R Z7596 u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z1007 20),Z4821,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1836,Z6272,Z1836,Z1836⟩,⟨(R u49 Z2577 49),Z7029,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3679,Z7735,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27130 ok27130)
