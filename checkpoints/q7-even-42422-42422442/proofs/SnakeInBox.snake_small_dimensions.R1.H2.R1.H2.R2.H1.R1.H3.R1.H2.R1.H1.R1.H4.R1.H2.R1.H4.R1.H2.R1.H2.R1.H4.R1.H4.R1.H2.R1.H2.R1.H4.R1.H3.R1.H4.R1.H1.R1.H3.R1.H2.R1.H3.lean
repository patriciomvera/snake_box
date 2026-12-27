import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s17527 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 900815593589293086) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 33538661720085) (lf 882782498684698636) (lf 33538661720085) (lf 33538661720085)) (lf 1663131) (lf 3522869)) (node (node (lf 5704687637) (lf 7896161332227578953792) (lf 5704687637) (lf 5704687637)) (node (lf 1007677) (lf 8781587017975575740452) (lf 1007677) (lf 1007677)) (lf 15906709733) (lf 11544059948)) (node (node (lf 123158188507292) (lf 137998776336406) (lf 123158188507292) (lf 123158188507292)) (lf 12953575601) (lf 16040911023) (lf 1135002774548742190)) (node (node (lf 103915728511141) (lf 1130534360702631992) (lf 103915728511141) (lf 103915728511141)) (lf 6510223437) (lf 135256306679992) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 8265105202209998159902) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025317) (lf 6789149498030877360148) (lf 134702591025317) (lf 134702591025317)) (lf 15101304989) (lf 3195205)) (node (node (lf 47832447049751) (lf 8265105231896812109908) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 1044926379995103270) (lf 2056371) (lf 2056371)) (lf 7986798663) (lf 16912769148)) (node (node (lf 1026915284114751620) (lf 1062939682415673380) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125908377247941) (lf 860209) (lf 1135014321366990912)) (node (node (lf 61026184060943) (lf 1130531063107223622) (lf 61026184060943) (lf 61026184060943)) (lf 48933972254741) (lf 1139548161054572732) (lf 117659824472116))) (node (node (node (lf 11476787339) (lf 954873083842953262) (lf 11476787339) (lf 11476787339)) (node (lf 93696104703966975552176150) (lf 792716003695263766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1827031) (lf 3539287)) (node (node (lf 729109) (lf 747682759824424974) (lf 729109) (lf 729109)) (node (lf 12953559213) (lf 936856480538820676) (lf 12953559213) (lf 12953559213)) (lf 128108541542600) (lf 810737553727979550)) (node (node (lf 466983) (lf 1130533259983028262) (lf 466983) (lf 466983)) (lf 114362699792580) (lf 16980549875) (lf 95667980976156)) (node (node (lf 131403384938639) (lf 127553751547992) (lf 131403384938639) (lf 131403384938639)) (lf 103367511432038939215151126) (lf 8523620417) (lf 123158187999296))) (node (node (node (lf 10671480971) (lf 7527136373262611120182) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 7674638258362913259556) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3252619)) (node (node (lf 14832345229) (lf 1130517865612050452) (lf 14832345229) (lf 14832345229)) (lf 4228243487) (lf 139104127590573) (lf 810742501865848876)) (node (node (lf 8633859947400709554314) (lf 1062946279485440048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854109071898132676) (lf 17114783987) (lf 13423067166)) (node (node (lf 105564995961004) (lf 1108015261108060268) (lf 105564995961004) (lf 105564995961004)) (lf 1007711) (lf 3473693) (lf 139652204838996)))) (node (node (node (node (lf 1335429) (lf 900819991635869726) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337364) (lf 6789068429939049660430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321741) (lf 3473719)) (node (node (lf 117110136348821) (lf 9298122889031309770816) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 1062939679261392932) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443613413) (lf 13087719478)) (node (node (lf 303139) (lf 1130533258909286422) (lf 303139) (lf 303139)) (lf 869299194305118384) (lf 909421) (lf 918833290969448500)) (node (node (lf 130304007577741) (lf 1130512371275055172) (lf 130304007577741) (lf 130304007577741)) (lf 123709085556937) (lf 1024123) (lf 105564793733166))) (node (node (node (lf 13221666949) (lf 900825490133614636) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 792714904183635988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353229) (lf 3211591)) (node (node (lf 118209782210711) (lf 698140415009931276) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 828759094365454384) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577798375) (lf 734173611149213724)) (node (node (lf 127005875364007) (lf 1130500274633703462) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 16577896691) (lf 1144026468625399884)) (node (node (lf 91276186993368266130636814) (lf 1130537660177088582) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 102762974726248130400632852) (lf 8523800687) (lf 105565330604086))) (node (node (node (lf 95118293049477) (lf 7527136372163099492404) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 828744800714293270) (lf 105015777091751) (lf 105015777091751)) (lf 1826975) (lf 3375457)) (node (node (lf 237595) (lf 1071941932995690510) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1108015258624950360) (lf 12685058205) (lf 12685058205)) (lf 15906726091) (lf 864780749256523806)) (node (node (lf 7046832165) (lf 828759098861748272) (lf 7046832165) (lf 7046832165)) (lf 1679563) (lf 16980549845) (lf 13423050780)) (node (node (lf 1450033) (lf 130852286480472) (lf 1450033) (lf 1450033)) (lf 1108007568553951382) (lf 3162371) (lf 14228717652))) (node (node (node (lf 11745353871) (lf 1135017069474971702) (lf 11745353871) (lf 11745353871)) (node (lf 4362543159) (lf 7674674287159932289060) (lf 4362543159) (lf 4362543159)) (lf 1990887) (lf 3187075)) (node (node (lf 10551816850382935736334) (lf 1062934734143586324) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12953575599) (lf 1135037413930598572) (lf 954857689941966892)) (node (node (lf 26941055082509) (lf 1130537658700693552) (lf 26941055082509) (lf 26941055082509)) (lf 14027415695) (lf 17114783959) (lf 123155906297886)) (node (node (lf 3691421747) (lf 8707529812508821061644) (lf 3691421747) (lf 3691421747)) (lf 1810643) (lf 3408159) (lf 138553498501216)))) (node (node (node (node (lf 1335431) (lf 7896071241543333707806) (lf 1335431) (lf 1335431)) (node (lf 101716973740197) (lf 6493929535256949604372) (lf 101716973740197) (lf 101716973740197)) (lf 8389369941) (lf 3440955)) (node (node (lf 954862087519248530) (lf 9372081002112122585152) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548443) (lf 7674638259462424887334) (lf 1548443) (lf 1548443)) (lf 16443547813) (lf 1638595)) (node (node (lf 1400995) (lf 792723704772952100) (lf 1400995) (lf 1400995)) (lf 1630403) (lf 909361) (lf 1144013272338382900)) (node (node (lf 6936768500368374268044) (lf 1130531062973005892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14430150867) (lf 2056435) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 1008916279237279788) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 8781478922788425629716) (lf 1499191) (lf 1499191)) (lf 8523620447) (lf 3457357)) (node (node (lf 963870385950048390) (lf 882790748511567884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 9076861030542101807152) (lf 4362575901) (lf 4362575901)) (lf 16040911047) (lf 819744752848519196)) (node (node (lf 1035927981061849222) (lf 1130512369261789222) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14430052551) (lf 16577880243) (lf 1144030866671910996)) (node (node (lf 97318524510375) (lf 1130531063778312272) (lf 97318524510375) (lf 97318524510375)) (lf 1098999269653364884) (lf 1148555360443547838) (lf 117659958689846))) (node (node (node (lf 918820095354028164) (lf 918844287226576948) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418967) (lf 8781695096670051434518) (lf 135801968418967) (lf 135801968418967)) (lf 12986944728738600517712) (lf 3162467)) (node (node (lf 1269907) (lf 747682760227078164) (lf 1269907) (lf 1269907)) (lf 16980091037) (lf 1941613) (lf 963859941058854942)) (node (node (lf 860209) (lf 891809493645049904) (lf 860209) (lf 860209)) (lf 42336231399437) (lf 16443416757) (lf 123155772080156)) (node (node (lf 4362477615) (lf 1071984265065775208) (lf 4362477615) (lf 4362477615)) (lf 53332287348821) (lf 3514795) (lf 116561923440716))) (node (node (node (lf 14161191059) (lf 9371909859828724056118) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 8781478931584518651940) (lf 466997) (lf 466997)) (lf 8929278100447367282850) (lf 3506557)) (node (node (lf 12819095695) (lf 747682760361295894) (lf 12819095695) (lf 12819095695)) (lf 12819292319) (lf 1135037413527748780) (lf 810743601377476654)) (node (node (lf 90673421238059478307651620) (lf 1130517868027969592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16040681615) (lf 16577650871) (lf 98967589650476)) (node (node (lf 12282388627) (lf 6493992581253686394892) (lf 12282388627) (lf 12282388627)) (lf 1827027) (lf 3457325) (lf 900818891990007836)))) (node (node (node (node (lf 1597579) (lf 1135017067864358942) (lf 1597579) (lf 1597579)) (node (lf 134702322573461) (lf 6789140490831622602772) (lf 134702322573461) (lf 134702322573461)) (lf 8389369885) (lf 3408193)) (node (node (lf 1237015) (lf 1135023667752697940) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 828753596807315494) (lf 1564827) (lf 1564827)) (lf 7449944167) (lf 14362632278)) (node (node (lf 99517413499013) (lf 936838892849070116) (lf 99517413499013) (lf 99517413499013)) (lf 1459221259950268482) (lf 7315726385) (lf 1135007172595253302)) (node (node (lf 1433647) (lf 1130534361507938372) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 114852565098911132447113276) (lf 105565196386356))) (node (node (node (lf 13356032135) (lf 9297969756748374245422) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 6789140491931134230550) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3539285)) (node (node (lf 466967) (lf 1130531059214909452) (lf 466967) (lf 466967)) (node (lf 8389107765) (lf 1062950674377670712) (lf 8389107765) (lf 8389107765)) (lf 15503777959) (lf 1144003926019784732)) (node (node (lf 7046750245) (lf 137999850078246) (lf 7046750245) (lf 7046750245)) (lf 114912455614661) (lf 68727329169461) (lf 1144037461594194016)) (node (node (lf 131403519221927) (lf 1130534362313244752) (lf 131403519221927) (lf 131403519221927)) (lf 1761367) (lf 8523849825) (lf 13423345728))) (node (node (node (lf 918828892453707908) (lf 1135017069340753972) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925142) (lf 7674593222366639472676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942181) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 828747553519894548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362592287) (lf 139104127639757) (lf 1135014319085289502)) (node (node (lf 11745468587) (lf 96767425839152) (lf 11745468587) (lf 11745468587)) (lf 59928551661581) (lf 69826975260759) (lf 95668115193886)) (node (node (lf 4362477613) (lf 1130538761970434152) (lf 4362477613) (lf 4362477613)) (lf 761939) (lf 3424537) (lf 139651667968076))) (node (node (node (lf 1220629) (lf 7822338327135587500096) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 7674737337554715590692) (lf 12953526453) (lf 12953526453)) (lf 7852630117) (lf 3408255)) (node (node (lf 15101075615) (lf 882790749182656534) (lf 15101075615) (lf 15101075615)) (lf 17114325151) (lf 140203773485231) (lf 918829992434565166)) (node (node (lf 90673421238059478307602444) (lf 1130531062167699512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1071978771065159822) (lf 16577896681) (lf 112161729380396)) (node (node (lf 64324987412517) (lf 7231952416195958210572) (lf 64324987412517) (lf 64324987412517)) (lf 1728715) (lf 3375413) (lf 9298023790048298139676))))) (node (node (node (node (node (lf 1106053) (lf 7084360459103108497438) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 936825694213242892) (lf 64324987297813) (lf 64324987297813)) (lf 9224371956932425629850) (lf 3359031)) (node (node (lf 46732801187861) (lf 8265096213702441074752) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 9002947946860493013028) (lf 516147) (lf 516147)) (lf 16443580645) (lf 13087637548)) (node (node (lf 123158188507292) (lf 1044920335768289302) (lf 123158188507292) (lf 123158188507292)) (lf 12953559225) (lf 17114718383) (lf 1144009973803499566)) (node (node (lf 97318390243469) (lf 1130537659237564472) (lf 97318390243469) (lf 97318390243469)) (lf 14027432137) (lf 16510779576) (lf 139649520484396))) (node (node (node (lf 11074117765) (lf 9371909846634584522782) (lf 11074117765) (lf 11074117765)) (node (lf 134702322458773) (lf 7674593213570546450452) (lf 134702322458773) (lf 134702322458773)) (lf 14832804045) (lf 3260741)) (node (node (lf 100615985488019) (lf 9371909876321398472788) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 8707908129171172032550) (lf 1400987) (lf 1400987)) (lf 7986798631) (lf 16913031292)) (node (node (lf 1026919682161262724) (lf 1071946881670430756) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 117111747289221) (lf 7047094321) (lf 1144019869408149568)) (node (node (lf 25841409253391) (lf 1062958374113345606) (lf 25841409253391) (lf 25841409253391)) (lf 64327403610133) (lf 1139548160517701820) (lf 123157382692916))) (node (node (node (lf 1155085) (lf 1135017068938100782) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 8560081966206000955414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17114587351) (lf 3359067)) (node (node (lf 5973155861) (lf 792718756098211854) (lf 5973155861) (lf 5973155861)) (node (lf 12953559197) (lf 1062957271447437380) (lf 12953559197) (lf 12953559197)) (lf 1925227) (lf 878300893987373086)) (node (node (lf 7046897703) (lf 1071947981182058534) (lf 7046897703) (lf 7046897703)) (lf 127556839325892) (lf 16443662549) (lf 98966515908636)) (node (node (lf 7010555477762724118670) (lf 138004279394392) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804116066455) (lf 1024097) (lf 138551351017536))) (node (node (node (lf 11745222795) (lf 7896071254737473241142) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 792723700276658212) (lf 35737953558581) (lf 35737953558581)) (lf 1876163) (lf 3277175)) (node (node (lf 103914386137229) (lf 85222083985428) (lf 103914386137229) (lf 103914386137229)) (lf 8523341871) (lf 130307497500845) (lf 819749701120606252)) (node (node (lf 1417261) (lf 1130533260654116912) (lf 1417261) (lf 1417261)) (lf 8117504253868195217548) (lf 16577880279) (lf 112160789856286)) (node (node (lf 12886352046) (lf 1130538762238869612) (lf 12886352046) (lf 12886352046)) (lf 680011) (lf 3490077) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 7527091324072197799966) (lf 1597573) (lf 1597573)) (node (lf 93091568007182266614972436) (lf 7674584203072756809742) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 8389402717) (lf 3506487)) (node (node (lf 117110136283269) (lf 9371909865326282195008) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 1098968476817227812) (lf 1564861) (lf 1564861)) (lf 15906676933) (lf 12886237248)) (node (node (lf 319523) (lf 1071941933532561430) (lf 319523) (lf 319523)) (lf 565315) (lf 7449976913) (lf 954862087988478004)) (node (node (lf 103915460010125) (lf 936856485035114564) (lf 103915460010125) (lf 103915460010125)) (lf 123159329734856) (lf 1040507) (lf 13423198254))) (node (node (node (lf 13221798021) (lf 7527136367765052981292) (lf 13221798021) (lf 13221798021)) (node (lf 9002839869819446395028) (lf 828743701202665492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832738461) (lf 3227975)) (node (node (lf 819742003734659206) (lf 738675560435449868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 8560118009296671146032) (lf 1548349) (lf 1548349)) (lf 15638257863) (lf 774708756574732316)) (node (node (lf 819750800901554310) (lf 828753601303609382) (lf 819750800901554310) (lf 819750800901554310)) (lf 1630279) (lf 16443662547) (lf 963886881576763476)) (node (node (lf 91277957943850287122169894) (lf 1130538759688732742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134704470204565) (lf 115457101795695841518534718) (lf 13423263798))) (node (node (node (lf 112710479093893) (lf 7896071253637961613364) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 8707691947592964833302) (lf 105015777091735) (lf 105015777091735)) (lf 17114587295) (lf 3408225)) (node (node (lf 253979) (lf 1130534357884059662) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 9076861061328427384936) (lf 16980091061) (lf 16980091061)) (lf 15906726059) (lf 918823944785068062)) (node (node (lf 466981) (lf 1130504673351368752) (lf 466981) (lf 466981)) (lf 15772262603) (lf 16980549813) (lf 112160655638556)) (node (node (lf 3288719405) (lf 138005219033176) (lf 3288719405) (lf 3288719405)) (lf 1108003719927611542) (lf 3187075) (lf 15034024032))) (node (node (node (lf 783713206178758790) (lf 7896125297933001785398) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466999) (lf 828752497295687716) (lf 466999) (lf 466999)) (lf 1892515) (lf 3219847)) (node (node (lf 10551960982613777399830) (lf 1130533258775068692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12953575583) (lf 1067481769849749676) (lf 1008900885470511148)) (node (node (lf 59926672416805) (lf 1107982275759226928) (lf 59926672416805) (lf 59926672416805)) (lf 16040730823) (lf 17114783927) (lf 138549069316126)) (node (node (lf 12282405043) (lf 6789077436038792790028) (lf 12282405043) (lf 12282405043)) (lf 1810635) (lf 3440927) (lf 139653010145376)))) (node (node (node (node (lf 1597575) (lf 9298023791147809767454) (lf 1597575) (lf 1597575)) (node (lf 101716973740181) (lf 6789077440436839301140) (lf 101716973740181) (lf 101716973740181)) (lf 6241820701) (lf 3473723)) (node (node (lf 954862087049461892) (lf 954875284611039308) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 792724799788285990) (lf 2056381) (lf 2056381)) (lf 15369543845) (lf 13691805772)) (node (node (lf 1466531) (lf 1130500274499485732) (lf 1466531) (lf 1466531)) (lf 1663171) (lf 7449747505) (lf 918834390481076278)) (node (node (lf 8707709976289488486564) (lf 1062957274601717828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16309199059) (lf 2056427) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 7822338316140471222316) (lf 13355835527) (lf 13355835527)) (node (lf 31339772698647) (lf 9076626827968315326484) (lf 31339772698647) (lf 31339772698647)) (lf 6510338079) (lf 3391829)) (node (node (lf 963870386419851398) (lf 1130512367516958732) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389140541) (lf 7674728341350577111096) (lf 8389140541) (lf 8389140541)) (lf 16040911015) (lf 864780749122306076)) (node (node (lf 8486322024707295297670) (lf 936839992360697894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15503794375) (lf 16309182643) (lf 1144031966183538774)) (node (node (lf 131403519221931) (lf 1062963871671484496) (lf 131403519221931) (lf 131403519221931)) (lf 1098995421161226388) (lf 1148555359906676926) (lf 123157516910646))) (node (node (node (lf 918828891447050372) (lf 954873084245606452) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 9076861016248450646038) (lf 135801968320663) (lf 135801968320663)) (lf 15101305041) (lf 3195235)) (node (node (lf 1269899) (lf 1130494775867523092) (lf 1269899) (lf 1269899)) (lf 1564735) (lf 8389501005) (lf 963877533244899358)) (node (node (lf 860217) (lf 1130512369932877872) (lf 860217) (lf 860217)) (lf 59928820162629) (lf 139104664330421) (lf 138548935098396)) (node (node (lf 401455) (lf 1130534363923857512) (lf 401455) (lf 401455)) (lf 5973401685) (lf 3547567) (lf 117661435084876))) (node (node (node (lf 12013723795) (lf 918844288031883328) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 9002839860469435924516) (lf 106115288719541) (lf 106115288719541)) (lf 1876069) (lf 3539325)) (node (node (lf 8191210140077751713934) (lf 792718756635082774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 17114325175) (lf 1957999) (lf 819750800632234030)) (node (node (lf 90673421184014633310388236) (lf 101165472350264) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1071978771065159878) (lf 135805995245751) (lf 100067101294636)) (node (node (lf 16308953267) (lf 8707601870102859120652) (lf 16308953267) (lf 16308953267)) (lf 1827019) (lf 3359023) (lf 900825489059872796)))) (node (node (node (node (lf 1335443) (lf 1144024267119116318) (lf 1335443) (lf 1335443)) (node (lf 103916265447589) (lf 7674584206371291693076) (lf 103916265447589) (lf 103916265447589)) (lf 15101305045) (lf 3440961)) (node (node (lf 3691241495) (lf 1144030867007455316) (lf 3691241495) (lf 3691241495)) (node (lf 2056383) (lf 8560118003799113007142) (lf 2056383) (lf 2056383)) (lf 7047274567) (lf 14362894422)) (node (node (lf 125906229502117) (lf 1130517866685792292) (lf 125906229502117) (lf 125906229502117)) (lf 1459221260487139394) (lf 893009) (lf 1144014371850010678)) (node (node (lf 26941189349415) (lf 1107993270875504708) (lf 26941189349415) (lf 26941189349415)) (lf 8929188018558074372242) (lf 139104664527069) (lf 13423247412))) (node (node (node (lf 891803995751956615) (lf 9371756733043346669614) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93694038668630720082395158) (lf 7674584207470803320854) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101321431) (lf 3359063)) (node (node (lf 729111) (lf 1062934733606715404) (lf 729111) (lf 729111)) (node (lf 4094009373) (lf 1098979471933505592) (lf 4094009373) (lf 4094009373)) (lf 1908841) (lf 774708756708950046)) (node (node (lf 3825606695) (lf 1044926383417786406) (lf 3825606695) (lf 3825606695)) (lf 128106595147973) (lf 13724936101522781798484) (lf 1144052854756982908)) (node (node (lf 131404458762415) (lf 1130537660848177232) (lf 131404458762415) (lf 131404458762415)) (lf 65426915254343) (lf 8523849793) (lf 112163071557696))) (node (node (node (lf 1171471) (lf 1144024268595511348) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 747687704002871332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 106994141370981130044981282) (lf 3195253)) (node (node (lf 10478164998020038606868) (lf 828743703551475732) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4228309039) (lf 139104127639725) (lf 1144003926154002462)) (node (node (lf 11611234443) (lf 138000521166896) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114947084) (lf 69826975031351) (lf 98966650126366)) (node (node (lf 532529) (lf 1130534364192292972) (lf 532529) (lf 532529)) (lf 1007709) (lf 3375389) (lf 117661971955796))) (node (node (node (lf 29139004465171) (lf 7896125303430559924288) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532897460) (lf 936838888352776228) (lf 105565532897460) (lf 105565532897460)) (lf 7315693637) (lf 3506559)) (node (node (lf 15101075613) (lf 891797948437413910) (lf 15101075613) (lf 15101075613)) (lf 1581121) (lf 16040943791) (lf 954858789453594670)) (node (node (lf 97318390292645) (lf 1062950677531951160) (lf 97318390292645) (lf 97318390292645)) (lf 1071978771065127054) (lf 16577896633) (lf 116559775957036)) (node (node (lf 31339638464533) (lf 7674674273965792755724) (lf 31339638464533) (lf 31339638464533)) (lf 2056403) (lf 3391797) (lf 954873082634993692))))) (node (node (node (node (node (lf 1138821) (lf 900818892124225566) (lf 1138821) (lf 1138821)) (node (lf 93089501971846011145191444) (lf 1062926485121859596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1810525) (lf 3408183)) (node (node (lf 99516339626131) (lf 9371900858127027437632) (lf 99516339626131) (lf 99516339626131)) (node (lf 516139) (lf 9076734923155465437220) (lf 516139) (lf 516139)) (lf 15638241477) (lf 12080930868)) (node (node (lf 15033958558) (lf 1130531059885998102) (lf 15033958558) (lf 15033958558)) (lf 12953559217) (lf 1144045712696983726) (lf 819754099167117364)) (node (node (lf 130304007577765) (lf 1107986673805738040) (lf 130304007577765) (lf 130304007577765)) (lf 15101206733) (lf 16510681272) (lf 98967723868206))) (node (node (node (lf 13221601413) (lf 900818893063749676) (lf 13221601413) (lf 13221601413)) (node (lf 6936804533563976614036) (lf 6789194534027151147028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980353237) (lf 3293509)) (node (node (lf 118208171532435) (lf 9372081019704308629600) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 9076861025044543668262) (lf 2056363) (lf 2056363)) (lf 6912794663) (lf 17046986878)) (node (node (lf 1368103) (lf 1130537657895387172) (lf 1368103) (lf 1368103)) (lf 8412634141899923931268) (lf 663601) (lf 954875282128011340)) (node (node (lf 61026049810471) (lf 1130533262130511942) (lf 61026049810471) (lf 61026049810471)) (lf 64327135043605) (lf 9335178535360133824700) (lf 138550545711156))) (node (node (node (lf 42334217805837) (lf 9298077843139431333934) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 8707655918795945803798) (lf 101717107957927) (lf 101717107957927)) (lf 14967038111) (lf 3391835)) (node (node (lf 729145) (lf 1044920335231418382) (lf 729145) (lf 729145)) (node (lf 16980123837) (lf 9076861042636729712710) (lf 16980123837) (lf 16980123837)) (lf 7449976939) (lf 819744752982736926)) (node (node (lf 860199) (lf 1107976778201088038) (lf 860199) (lf 860199)) (lf 127557309112518) (lf 16443662517) (lf 100066027552796)) (node (node (lf 8781505959783715651750) (lf 129752774836312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1108007568553951430) (lf 1024065) (lf 139650862661696))) (node (node (node (lf 10671480967) (lf 9298023804341949300790) (lf 10671480967) (lf 10671480967)) (node (lf 3825655861) (lf 8560081973902582349860) (lf 3825655861) (lf 3825655861)) (lf 1876131) (lf 3309943)) (node (node (lf 8117414155484147122316) (lf 1044920335634071572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8523341855) (lf 139104127393965) (lf 918828892922937388)) (node (node (lf 26941055131685) (lf 1071953478740197424) (lf 26941055131685) (lf 26941055131685)) (lf 8707854109071898132620) (lf 16577880247) (lf 116558836432926)) (node (node (lf 12886352044) (lf 6051198665889813790732) (lf 12886352044) (lf 12886352044)) (lf 104576584825608356753915930) (lf 3522845) (lf 138552827412566)))) (node (node (node (node (lf 1138823) (lf 8264961087021922041886) (lf 1138823) (lf 1138823)) (node (lf 93091568025196665124454420) (lf 9076861011850404134926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6510321693) (lf 3359035)) (node (node (lf 810733704834072708) (lf 9298167925027583557696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 9076861023945032040484) (lf 1548467) (lf 1548467)) (lf 15906676901) (lf 1638435)) (node (node (lf 1351843) (lf 1107970730551590934) (lf 1351843) (lf 1351843)) (lf 581699) (lf 909417) (lf 1008905283517022260)) (node (node (lf 130304812884133) (lf 1130517868833275972) (lf 130304812884133) (lf 130304812884133)) (lf 1728595) (lf 2072827) (lf 112161863598126))) (node (node (node (lf 882795696851353733) (lf 7896071249239915102252) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9002857884217955877012) (lf 8560117993903508357140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16980353181) (lf 3293511)) (node (node (lf 963857191810515078) (lf 747682759690207244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 936845485422542896) (lf 4362575925) (lf 4362575925)) (lf 15638257831) (lf 783715955829489692)) (node (node (lf 1035927981531652258) (lf 1130504672680280102) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 179227241013314) (lf 16443662515) (lf 1135023667417153620)) (node (node (lf 91277957880799342247591950) (lf 114359611883600) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1098999269653364932) (lf 1148555360443678942) (lf 112162400469046))) (node (node (node (lf 112711552966797) (lf 9298023803242437673012) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 936831191771381782) (lf 101717107859607) (lf 101717107859607)) (lf 1843297) (lf 3514795)) (node (node (lf 1286299) (lf 698140415546802196) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 9076870070726705397868) (lf 12684992669) (lf 12684992669)) (lf 16040943787) (lf 954852741804097566)) (node (node (lf 860197) (lf 882802294390292528) (lf 860197) (lf 860197)) (lf 1925323) (lf 16443547861) (lf 116558702215196)) (node (node (lf 35737416622125) (lf 1062977065811017832) (lf 35737416622125) (lf 35737416622125)) (lf 1108007568553853078) (lf 3318163) (lf 16913072252))) (node (node (node (lf 10134659219) (lf 9298077847537477845046) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 8560118002699601379364) (lf 4362543157) (lf 4362543157)) (lf 1990891) (lf 3391869)) (node (node (lf 10671546511) (lf 1130537656821645332) (lf 10671546511) (lf 10671546511)) (lf 17114341567) (lf 1135037413930401964) (lf 1135001675037114412)) (node (node (lf 59926672416781) (lf 1130538758212337712) (lf 59926672416781) (lf 59926672416781)) (lf 14027382927) (lf 16577781975) (lf 139648580960286)) (node (node (lf 12148170899) (lf 8707538819708075819020) (lf 12148170899) (lf 12148170899)) (lf 2056413) (lf 3473695) (lf 139654889193596)))) (node (node (node (node (lf 1204363) (lf 954873082769211422) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 7674521155976508391444) (lf 134702591025331) (lf 134702591025331)) (lf 8389369933) (lf 3506491)) (node (node (lf 7822230220957683957892) (lf 1135019269706186828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 8560081975002093977638) (lf 1564851) (lf 1564851)) (lf 9003074085041038983332) (lf 14228414548)) (node (node (lf 1351717) (lf 828752501791981604) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 893033) (lf 954863187500105782)) (node (node (lf 8707709976289488486540) (lf 1130533261996294212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916691) (lf 2072701) (lf 139649654702126))) (node (node (node (lf 11208417415) (lf 7084360467899201519662) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 936830092259754004) (lf 65424767508503) (lf 65424767508503)) (lf 8523604055) (lf 3424597)) (node (node (lf 188437) (lf 936833944040112140) (lf 188437) (lf 188437)) (node (lf 4094074925) (lf 8707746009480191049784) (lf 4094074925) (lf 4094074925)) (lf 16577781959) (lf 954852741669879836)) (node (node (lf 3288653861) (lf 1130517866820010022) (lf 3288653861) (lf 3288653861)) (lf 15503909063) (lf 9224480056519836713138) (lf 1135030262339436640)) (node (node (lf 105015240155303) (lf 1130533262801600592) (lf 105015240155303) (lf 105015240155303)) (lf 9003002017000365523092) (lf 9408965512754617893054) (lf 138550679928886))) (node (node (node (lf 918828892453707914) (lf 963880283500363828) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010591510958326464662) (lf 6494001601647080685604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709958095056) (lf 3309923)) (node (node (lf 1286173) (lf 792718756500865044) (lf 1286173) (lf 1286173)) (lf 4362592311) (lf 8389500973) (lf 1008895937332641822)) (node (node (lf 1400875) (lf 936845489918836784) (lf 1400875) (lf 1400875)) (lf 44535388872717) (lf 9298262528114529304756) (lf 139648446742556)) (node (node (lf 4362477615) (lf 1130537662458789992) (lf 4362477615) (lf 4362477615)) (lf 6510288983) (lf 3195149) (lf 123158993305676))) (node (node (node (lf 14161207443) (lf 954873085050912832) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9076626836764408348708) (lf 12416639157) (lf 12416639157)) (lf 7852597349) (lf 3359103)) (node (node (lf 12953313437) (lf 828747553654112278) (lf 12953313437) (lf 12953313437)) (lf 12819226783) (lf 8523735087) (lf 878301994572759086)) (node (node (lf 90673421238059478307651596) (lf 138001058037816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 999913480043151502) (lf 140204310192311) (lf 105564659515436)) (node (node (lf 8929043885775664726162) (lf 6494001588452941152268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056415) (lf 3408175) (lf 7527136358968959959068)))) (node (node (node (node (lf 1597587) (lf 7896125284738862252062) (lf 1597587) (lf 1597587)) (node (lf 103916265447573) (lf 8707601874500905631764) (lf 103916265447573) (lf 103916265447573)) (lf 15101305037) (lf 3547567)) (node (node (lf 5838725143) (lf 1135024767264325718) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 8707691956389057855526) (lf 1466539) (lf 1466539)) (lf 7986864231) (lf 15033720928)) (node (node (lf 810742502000967812) (lf 90170356072484) (lf 810742502000967812) (lf 810742502000967812)) (lf 125907840344261) (lf 892977) (lf 954868685058244672)) (node (node (lf 26941189316623) (lf 1130517868967493702) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 1139548161054703836) (lf 112162266251316))) (node (node (node (lf 1006739467) (lf 9297978763947629002798) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 6789149499130388987926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1843423) (lf 3424599)) (node (node (lf 5973155863) (lf 1071941932861472780) (lf 5973155863) (lf 5973155863)) (node (lf 8389107741) (lf 8707908139066776682552) (lf 8389107741) (lf 8389107741)) (lf 15638257865) (lf 783715955963707422)) (node (node (lf 401447) (lf 1130531060959739942) (lf 401447) (lf 401447)) (lf 128107132035271) (lf 13724936101522781798452) (lf 1144052856904466556)) (node (node (lf 131403519221903) (lf 1107999867945271376) (lf 131403519221903) (lf 131403519221903)) (lf 65426915254295) (lf 1040481) (lf 116561118134336))) (node (node (node (lf 148437156880394) (lf 7822338320538517733428) (lf 148437156880394) (lf 148437156880394)) (node (lf 9076653869361651826838) (lf 8560036937906308562980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892581) (lf 3309941)) (node (node (lf 10478164998020038606860) (lf 1130504671472320532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 4228309023) (lf 130307900154029) (lf 783720904101576748)) (node (node (lf 15772000427) (lf 1044931880975925296) (lf 15772000427) (lf 15772000427)) (lf 130306155323589) (lf 13798732086116386390102) (lf 100066161770526)) (node (node (lf 106114751783085) (lf 1099008061853302892) (lf 106114751783085) (lf 106114751783085)) (lf 778323) (lf 3391773) (lf 123159530176596))) (node (node (node (lf 3557007381) (lf 9298077853035035983936) (lf 3557007381) (lf 3557007381)) (node (lf 499763) (lf 8560226089090658467876) (lf 499763) (lf 499763)) (lf 7852564549) (lf 10940022812)) (node (node (lf 12886196380) (lf 936833944711200790) (lf 12886196380) (lf 12886196380)) (lf 11806208975238779568176) (lf 17114718439) (lf 963877534318641198)) (node (node (lf 130304007577771) (lf 1130533261190987832) (lf 130304007577771) (lf 130304007577771)) (lf 1071978770662473870) (lf 16577798329) (lf 117659287601196)) (node (node (lf 64325255864357) (lf 828739303156154380) (lf 64325255864357) (lf 64325255864357)) (lf 1728667) (lf 3424565) (lf 1135017067730141212))))) (node (node (node (node (node (lf 1204357) (lf 7084369466302363254814) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337380) (lf 9076861010750892507148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510321749) (lf 3424567)) (node (node (lf 99516339626117) (lf 8265105220901695832128) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 1044925280483475492) (lf 417835) (lf 417835)) (lf 15638241445) (lf 12215148598)) (node (node (lf 15033958556) (lf 1062934734277804054) (lf 15033958556) (lf 15033958556)) (lf 12953526449) (lf 7449976937) (lf 864790095440904244)) (node (node (lf 130304812916909) (lf 1130538758749208632) (lf 130304812916909) (lf 130304812916909)) (lf 15101206729) (lf 16376463544) (lf 100067235512366))) (node (node (node (lf 11074183301) (lf 7527082324569524437036) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 7674638249566820237332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832803997) (lf 3162439)) (node (node (lf 100615985488007) (lf 666609718919331852) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 7674674293757002055728) (lf 2056347) (lf 2056347)) (lf 16040927463) (lf 17047249022)) (node (node (lf 3691372583) (lf 792724804284579878) (lf 3691372583) (lf 3691372583)) (lf 8412670170696942895236) (lf 7986913395) (lf 1144026466477916236)) (node (node (lf 61026049777679) (lf 1130534361642156102) (lf 61026049777679) (lf 61026049777679)) (lf 102762089264516544363790356) (lf 2089087) (lf 139650057355316))) (node (node (node (lf 1206988891270258698) (lf 900825490670485556) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 101717107957911) (lf 8781442895090918227990) (lf 101717107957911) (lf 101717107957911)) (lf 2089183) (lf 3318163)) (node (node (lf 1261056277933637652) (lf 1062934733740933134) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 1062963868517204048) (lf 12685058221) (lf 12685058221)) (lf 16040960235) (lf 878301993499017246)) (node (node (lf 401445) (lf 1130538757541249062) (lf 401445) (lf 401445)) (lf 127557309112516) (lf 16980549861) (lf 105563585773596)) (node (node (lf 8781505959783715651726) (lf 138004547862616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 999917328870719638) (lf 794689) (lf 13691846732))) (node (node (node (lf 11745222791) (lf 963880283634581558) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 7231952429390097743908) (lf 3825655861) (lf 3825655861)) (lf 1925351) (lf 3449251)) (node (node (lf 1302559) (lf 1130531059751780372) (lf 1302559) (lf 1302559)) (lf 12953575607) (lf 1135037413930598604) (lf 918841537910636588)) (node (node (lf 24741897609229) (lf 1098975076504469552) (lf 24741897609229) (lf 24741897609229)) (lf 8707854107422429315212) (lf 17114783975) (lf 117658348077086)) (node (node (lf 1466419) (lf 6493920523659648335884) (lf 1466419) (lf 1466419)) (lf 1827037) (lf 3359007) (lf 139652339056726)))) (node (node (node (node (lf 1204359) (lf 7822284265248361283614) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593222676) (lf 6124994653782087483412) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241820749) (lf 3391803)) (node (node (lf 954848892909928580) (lf 9371954901322555981888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548459) (lf 6789194543922755797030) (lf 1548459) (lf 1548459)) (lf 16443547845) (lf 1638563)) (node (node (lf 1368227) (lf 747687708499165220) (lf 1368227) (lf 1368227)) (lf 1614019) (lf 7449944113) (lf 1135006073083625524)) (node (node (lf 130303739076749) (lf 107762542116932) (lf 130303739076749) (lf 130303739076749)) (lf 5839167571) (lf 2089211) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 918844286689706028) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424645268) (lf 8707691946493453205524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 3391821)) (node (node (lf 963870386419851410) (lf 792718755963994124) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 1044931877553242160) (lf 4362575917) (lf 4362575917)) (lf 16577847527) (lf 810737553593761820)) (node (node (lf 1035923583015338118) (lf 1130511269750145062) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1468229559387742274) (lf 16577880275) (lf 1144030864524427348)) (node (node (lf 91277957943850287122137102) (lf 138002668650576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 990909030104334484) (lf 1148555360443678910) (lf 116560447045686))) (node (node (node (lf 774704907278172292) (lf 9371810779537410097204) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 1062931982679998486) (lf 135802102669479) (lf 135802102669479)) (lf 6510288977) (lf 3539297)) (node (node (lf 1302683) (lf 1130493676355878932) (lf 1302683) (lf 1302683)) (lf 16980091053) (lf 9224444023324234301610) (lf 954870333990141982)) (node (node (lf 466993) (lf 1130511270421233712) (lf 466993) (lf 466993)) (lf 1679437) (lf 16443547829) (lf 117658213859356)) (node (node (lf 3288719405) (lf 1130533264412213352) (lf 3288719405) (lf 3288719405)) (lf 9076798001593970114710) (lf 3449251) (lf 17047289982))) (node (node (node (lf 12013707411) (lf 8265105215404137693238) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 8707691955289546227748) (lf 4362543157) (lf 4362543157)) (lf 1990819) (lf 3416479)) (node (node (lf 12819095703) (lf 738675561106538518) (lf 12819095703) (lf 12819095703)) (lf 12819292335) (lf 9298226494919463764140) (lf 1144008874291871788)) (node (node (lf 59926403915789) (lf 1130512370469748792) (lf 59926403915789) (lf 59926403915789)) (lf 16040730767) (lf 16577781943) (lf 95669054717996)) (node (node (lf 16308936883) (lf 6125057699778824273932) (lf 16308936883) (lf 16308936883)) (lf 1810587) (lf 3391789) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335435) (lf 963880282023968798) (lf 1335435) (lf 1335435)) (node (lf 134702322573477) (lf 675621313871790100) (lf 134702322573477) (lf 134702322573477)) (lf 6241755165) (lf 3375425)) (node (node (lf 954862087519248516) (lf 1008922878186094676) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564843) (lf 7674674288259443916838) (lf 1564843) (lf 1564843)) (lf 1892455) (lf 14228676692)) (node (node (lf 3557138469) (lf 1130504672546062372) (lf 3557138469) (lf 3557138469)) (lf 1613893) (lf 7315726417) (lf 1008906383028650038)) (node (node (lf 8707709974640019669132) (lf 1071964473856475204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16309215443) (lf 8389566573) (lf 100067638165556))) (node (node (node (lf 13355901063) (lf 7527082325669036064814) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 9076861015148939018260) (lf 30239992635415) (lf 30239992635415)) (lf 6376054815) (lf 3490133)) (node (node (lf 5972877333) (lf 1044920335097200652) (lf 5972877333) (lf 5972877333)) (node (lf 4094074909) (lf 8707800052675719594040) (lf 4094074909) (lf 4094074909)) (lf 16577781927) (lf 1134996726765027356)) (node (node (lf 319525) (lf 91269867700262) (lf 319525) (lf 319525)) (lf 8486466154191170060422) (lf 2007157) (lf 1135030264486920288)) (node (node (lf 97318524477583) (lf 1071971070926241872) (lf 97318524477583) (lf 97318524477583)) (lf 1098999269653250196) (lf 1040509) (lf 139650191573046))) (node (node (node (lf 7527046286980775231620) (lf 1008916279774150708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 6789149506826970382372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 843877) (lf 3285391)) (node (node (lf 10478020865789331144716) (lf 1130500273425743892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362592303) (lf 7315497005) (lf 1134996726899245086)) (node (node (lf 3154485291) (lf 1130517867491098672) (lf 3154485291) (lf 3154485291)) (lf 59928820162573) (lf 2023543) (lf 94568603549726)) (node (node (lf 401453) (lf 1108013062084804712) (lf 401453) (lf 401453)) (lf 6510288981) (lf 3244303) (lf 138552156323916))) (node (node (node (lf 14161436819) (lf 1135017070146060352) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 7674728330355460833316) (lf 12953526455) (lf 12953526455)) (lf 7047258181) (lf 3383707)) (node (node (lf 15100797085) (lf 1130504671606538262) (lf 15100797085) (lf 15100797085)) (lf 17114325167) (lf 17114718443) (lf 864786796906020910)) (node (node (lf 90673421238057828838834188) (lf 1044936279022436408) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1071971074081079438) (lf 9372058511608756486326) (lf 13423181868)) (node (node (lf 1482805) (lf 6789149493632830849036) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 3457327) (lf 7896071240443822080028)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298077834343338311710) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 6494001592850987663380) (lf 101716973625493) (lf 101716973625493)) (lf 16980386013) (lf 3178821)) (node (node (lf 5838921751) (lf 1144052857240010876) (lf 5838921751) (lf 5838921751)) (node (lf 1466523) (lf 8781478932684030279718) (lf 1466523) (lf 1466523)) (lf 7449927751) (lf 15033983072)) (node (node (lf 1026919682631049378) (lf 1044925283906158628) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 125908377215173) (lf 7315529777) (lf 1135012670153392192)) (node (node (lf 61026184060967) (lf 1044943975603830854) (lf 61026184060967) (lf 61026184060967)) (lf 64327403610181) (lf 1139548161054703804) (lf 116560312827956))) (node (node (node (lf 9597722763) (lf 9298023799943902789678) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 6789194535126662774806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17114603743) (lf 3490135)) (node (node (lf 466965) (lf 698140415144149006) (lf 466965) (lf 466965)) (node (lf 12953559221) (lf 9076861034940148318264) (lf 12953559221) (lf 12953559221)) (lf 15638241481) (lf 878297595452440606)) (node (node (lf 7046832167) (lf 1062940781927301158) (lf 7046832167) (lf 7046832167)) (lf 128107132035269) (lf 13724904574675183108148) (lf 86871887822876)) (node (node (lf 131403384971407) (lf 1130538760359821392) (lf 131403384971407) (lf 131403384971407)) (lf 65426780905495) (lf 1040449) (lf 117660629778496))) (node (node (node (lf 148437157003279) (lf 9298077846437966217268) (lf 148437157003279) (lf 148437157003279)) (node (lf 9076653868811560468630) (lf 6789194542823244169252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925349) (lf 3211639)) (node (node (lf 85837127663780156267462668) (lf 1130512368053829652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8523341879) (lf 139104127590605) (lf 878297596391964716)) (node (node (lf 15772016811) (lf 1130531061630828592) (lf 15772016811) (lf 15772016811)) (lf 114912724033677) (lf 13798700558169410289718) (lf 105563719991326)) (node (node (lf 11879694508) (lf 1130537662727225452) (lf 11879694508) (lf 11879694508)) (lf 778315) (lf 3440925) (lf 138552693194836))) (node (node (node (lf 5704491029) (lf 9371864829330008408128) (lf 5704491029) (lf 5704491029)) (node (lf 499755) (lf 8707800041680603316260) (lf 499755) (lf 499755)) (lf 7852564517) (lf 13087506460)) (node (node (lf 15033680028) (lf 85222218203158) (lf 15033680028) (lf 15033680028)) (lf 12953575609) (lf 140203773452463) (lf 1008901984982138926)) (node (node (lf 130303739125925) (lf 1071957876786708536) (lf 130303739125925) (lf 130303739125925)) (lf 1712209) (lf 16443580601) (lf 123156845821996)) (node (node (lf 64325255864341) (lf 8707691942095406694412) (lf 64325255864341) (lf 64325255864341)) (lf 2056395) (lf 3506485) (lf 9298077833243826683932))))))
set_option maxRecDepth 524288 in
private def p17527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc5058199015e039c02f4245821e093c25b812c8263043c098812f048a06d222bc10f08ad18ce33786328cb72b6c17e431b86160c6a329c24d006a2c3409584b3036e06ea099c035021e094c099433b83720cea323c49b065918b60a881868c1b2d1c281c10f0a05018e031801e8abb106c22a4503849a2b9a252cb4f0c65115e25b8b5e8847140c588437b862200dc1e1833686ef108c1d8421d85f603f2109c349080506ee1bb83f306f506ce33b860d0511061e0c381b3006e2d920d9ca7d030e115c53c891b1232194c52c84a50afa15fc53d8a8515062d0c1dd85270c5a191c332855f0aba08c42d48a81027a29840608a1b060e09ec109821d03c606ec0d982a88cab10f422a4653806a2d92312c05d0495115e5348457006a050452c4621821e2b9a1dbc57104b50ece1d983e9076d14ee2b883ca864f0c3c19344a3865a017602e8b3f0c55127e310866b16d111ce0db8b0888b31104201445796a629a219dca810497127c196418794fa061c22b845908e62dac542824b14fe2d74534857f16ce29ec5418a5908fa29dc19d84ab094e29e45408b43077616a4251433b827a2984260833b14f22d0c1dd862d0c56191c33086650bae157c2ae8231024e08e42d385a914762a042638b4a894718b4599855c88b71584238424b88f22a0c2bf8b44848f14b4154418794fa196c2408b6b150a2d74534857f14f62a0c2938b6714b2042c251813d14c2061c53b824714f212ac19d84c0848f2dac5428b5d14d22d9c52c84a30afe2a0c2938a7b16860eec329862d094e191c54086650b5215720c3c91b12320c2c1e6839f0a7602ec31285951476191c32a865d08b614fc26181f709d2061c0be830704f6091c12582a88ca72dac5ae8a6916ce296409e8a61150a128c085857f1506149c53d830d16860eec314862d0c5619ac32386610ca619942eb845b0aba157c26185a70b5208c40938239150228ec5a5c505037a282c02f80e701822d2a5b5c57d16892d26335865308b52cce32386648cb729fc32d84ab16662a145a48a59028229a42bf8a7b1506149c2cb853b14ee2d5e19d8485098114ee1cf83cd0a7617362e6862496932d2432d4b3389560c4448d857d14d205040a78a5914c2043c098812f168215c42b281b1066e12fc5ab84708cb729fc53c8a7b018a29a42be857f16ce2a145418a5909422d0c1dd85270b2e18a4316866b0c8e196c332853b0a7a157c1ce839f074607dc11c8a77143628ec0148b3296d318a45944b67895a2c345b2ca3b017629ea5b1c01500ad2d8626384ea96bf093c0984b4994f612ac5ae8b4914d12d760628a7a96b717742f44b5982be0aa25abc34d099d2d56071809496a702e451d4b51895a2c325a7c66f0c9611425a6c10f02612d2e57a8a1a96932c345a3c0bb14752d1653d80c514d12d0e18684a107760cba5a0c1b916110fc62368504879b0c2c23e839f06350f2e1e583f1079909761c883c884b7096c14a825c967f19842eb4b3d800e000c0554b3b800602b2117c5690ad602ba115c22f051a08aa577c44106620f12573c03915cd197e22d855d0ca619ac32f40b385ee2bba057c0b3001e02ba585c56b16152ce6086802302392cde1a4837489e301b404644ed89e2117c27645f18cb217c259ac06d01592cce0368092807f00fc0294133896e04ca452c2e91149181e3338606966300fc0284b2f81a603340284b2d8c5219ac32d4b2b802211c2594c4a5065b0c341964b2783d60aa2592c029011d2c8e08784b308e12c860ac81c291db260c0fd88ec8c6b199c31a4b1f80d60dd218cc30b0631189e3348626963b0fbc20083628a57164429584028aa7154c2d045b380da023a02cc44b05f216ca02ac055000a01622bac58f088615d42d84b1b81960b7404d80ea96330bb42c785610b61168e2c782ed087e16c425782c5083e168c2638096962f10fc44748a582b207740e3488f8b1e0bb42d945cf8782173c2f5488d914a223c2db888c914b16fc2e288a4962b10a42d14529869a164c22384f70b660a5c26740978b1a16842d18529091211c2048c091000e025a589c58f0ac216c41f885348bb3199c2ec4b1185ee16d2587c48709812c36087824d02612c2e17985ae9613043c256812e960f041421080fc960b07ac12b45b58b1e16d2580c30f16012c0e187810d0056007a580c32907060c9a465c423080517362e6865c9193232c464840295fb124c0158324836b06d40d882a895e30db457e45e795e2179a57fc58f0b652bf61b581c695f7163c09984b3096e16d257cc4b702612bde03980aa95eb01b40554af38b8620fa578c6770c9125564aa836d12a12bbe2c784470a0616ca576c10f097204ca300c41d07120d8a2e9c5d30c012bae2c685a295d319ac3104ae7897204c231dc6770c7518fe2ee864a8bdf19bc2f7463d8c9a18fa2e7c5cf0c79182e31f864d0c152b761608adc95cb17f433385de8b5f163c2d74ae382b20712570c5d10ce12b7e088811305512b760ac81948ca30b543284adb8c32177633785dc8bf719bc2fd4ad986260c542014ad78d221a3c00f4ad5871e0f023fec1eb15a90ace15982b10ff92b560ac82c705512b4e064841901b519460f4823e8b97172c328845a8bef19642fb45f38cee17ca568c391076119b6337866c959f19dc2f346758cee19d22e8c5d10bc5) (ReplayFast.packedGroup 6 0xdbc1b286e7115722b409a813f1156286c45b46e781a2034c0b686e511620d5c5818933026a017a231c121021a118c00f46e581a2034c37286e7003d22c645a835706a622c245ac8b506b2262a5a7c147027a243a5a2c2910546065406880d3168a007c45d810d124205a43404b4585220a8c0ca8b4b127e2d1409a892096970344069810f003e118c28e88bb169604844904b4b82d21a0a36fc0d101a61b7c36e801e968f05ac4554b4588c604822a9c4250596154a13dc08904f52cfe110811e8c37011406e43f98c0e186a1f9c40d14a5022e04585510765012e02580e482f30fe41f983c882e705e413f81729673109c2a48b3385a2168258bc38f07a60ea255fc42d157d05d615781cd02e90836143820c962b15a422185a4962315a4211417582ae05d2586c43f05ee2bfa57ec41f15d52bee25b812c95f314e41044aed858a2baa573c1cf02ae135c02281748c9b0dec326825688d3123409043f188d20fc256dc24d006a2bd2566c5310c152b2e246811e959315ac2d24ac582ae073c0ba4abf85a22baa558c28702ca081a552c54b0b412a362448b60950b07ac1144a838c0e17aa540c48f064929fe259812c94fb00c40e34a7b826e2a5231cc5e50c7129e60c8848d024529a61c883c694c3049c11e460f83d2049c30785f70355294e03e80da8cf70e441d6440f83f206ca06fc2b5081e011404180de8c7b18f433d4a378922047a506c487023d19a6038801e8c1701bc0fa433b887e16920e0c3a50cd1058e01881c0808f011c5528163026e0cec0138a8c8677058c0238aa5026e05040a28a8d157e0cec565432789260c9a0c5c60b0781011e023818b1595281e013833a8a5b14b40fa49e3888e16924f0c02116a9011e02381511561189601384910446048a311c49300560ca2266c4cd02c1011e02381b9096604bc01a8a608c1b0bcc2d245d58442048a193c02b064d0d2e19c834a899f121419f834b804a183219dc4870497087c0914249867e13020dac34b099d04c60f58258808f2b3402381311596062c5528137151a009c0b1418b94c218b455f80c5159104c6001814502a605440a68aa5157e2ac45468027004628dc5038131158a188c529824d025606640db8a0d007a1892098c153157e05145528503016a294a023cacd0316281c0238acb02622a3409b814b14d104c64f189e1090e048c0988a5304922a940a081b5157d092601a833a836b087c0b1ca3701822b22098c0b9016a2afc10f8a36808f278c4f0814502a605440a68aa5157e2ac45468131001e00e401a8031158a294c50680b5007a092c51b8629043e175408e808d02c60354023413194f204c422e8123024208440bd81b5055209240954a798302086c08e4a77897204ba0c5c18b151a053409b814b159629a65528abf0c5a298652980bb1591117e22681068317298455f818b154a051409e845e94c3053c0a9845f95622b2c0c18a1a8317278c4f0818b14c22ac20c5c18b0306048459c845d08be084409881b5001a04b40b08249055129860a88acb090e18b40918a53043e02d451b418b8436062a52cc491024528ee1f383c89437121c0904459872211620c5c18b02390cee2568487169a04bc091833b0241282e24981229237124c090465183060482311c0b7159107060e086508c271504238455f8a4e0f342af86130c45017612581a100b9246625b812e90cf057c23843ab87560ca240bc44901e520262a883ac8ffb113408046778332077a337c44d01fd19ae20f859c8cd311f418d46678cce205c04d88668ccf027c04e88088ccb112417880f28cc7112c0794661887e115232cc48109810006000861e8caf06e4328c4b3025d193625c83368c8b043c57d460d861e1832321c4a70981154e2c685528b47168c58b40db8192036a074c0cb01d116662c4859881bb032406e40df8192037a06bc0c901ad036606480d88c3b098c32840eb819603aa2d5c58b0b55179630e85e48c6f193431b46318cb218c22fec6670bf9184633786108b9319bc2e4462f8cde18ba1f2c67707c9180e33b86028c27195c33145d58cd61752000c66900010f9632183e48c2319141f242898c220a22307c61305111726307828880031724000465d8b1a2c52329c035161916c62568b0e8a6b164429a4161822205822d6c58f0b5916962c785b0825f043c097412d821e04b2072c0cd01c9048e0868122823f043408f4121821a0482095c10f02550ca61878328899f164c26745a18b1a16822cfc58d0b3d16762c6859c866f0c4419b41f5822607d21cdc31507350476086811c81e7033c07944b58b1a1692192c30f0649061e01a81868847111c211437b896a0dea316c03516a111ce01884728aeb0bcc2ba40598b1e0162315c03915d918561878afc8c1b0d7c1924297853a0a5c12b45e387220f122ebc4c709cd0cee17787fc865f178c144864d0c29094e25784c708e1061e087825315f1017e0c3815314d2051452c805f0c1a29ea02fc187028a2964087815314d229e4186849b06760ee4197862b0cc2175c3168a1b14f602ec51d824d006a2bd4076812b01ce282c0cc805e8c5b061c0a28a59021e054c534862d14c202d43298a3a8677061c53c814514b2043c0a98a690c5a29845b2824d006a04ac19d862b0cc2175c3168a61030e051452c8035021e054c534824d0256)) (q (ReplayFast.packedGroup 6 0x24344b08943006601ac0db898a928724344b0893b12420dfc4a180311315250e20083f701a6033c03581bd06e5243649d890d11760dfc15182910392064c20080cd07de034c02a804f004a0d8249dc93b127e243445d837f1336060c09e896092770dfc20083f7127600c44a1499f940e02d4474499b8046100406683ef01a6015c48d83609277243445d80d300460dfc1f7840101a22c0c1b08b2e921b0dfc021893b118e266c49f8031121a00b24cdc141027a25ec4b08997860e23124c7c14d139924360db80310cae24324c5c137127d24ee02d837f0802010c1fb891d127604bc4a1c03906e924ee48e805b06fe10041fb837900b60dfc20083f7037223e41ba49338baa048c10f83b0923b24fc0a0891d026e25ec4908a070dbf1b7c474491d927e05144e6490d88020fdc47c837291fb259409e894291f300e453b48c98c320bf2462c0cd019e03f2461c8c3124e054449d48c3827a05144ae48bd84f20c2245bc14f12551dde0088013094e0db21f2c35107c9180606680cf01fd140e32484508943131c2598299053e12042898b230aca0962126c0b711a1067e3e38749008a1dda097c12f0942067c126840107ee0dcc1ba813d02c624ca250c52504990686316890a833f093446184a101a6034418881a1021e007c0a3891f004e23940cf80b51205067e06980d10622043c00f8147123e009c4728503033d12860d0812f005a12842408311098e2c8c25c840107de0a7c1fe862116ae15941b185350a82139a289c10f06d912860d0812f049a10041fb829907de0ff425083630c02140c22b85b50792144c4db89ad11fa23144de451387ee0ff41e482990b6a144c4cb898f1336231447c451387ee0ff41e488b70a26272245bc29907ee16d445b80bb121922de45b8355117a22a4462c3bd0b521f9a45bc7d3077a144c485483388aa040606680cf0201180609783f7019e0a44066829907de115418481028943068425c8b5686db120414f83fd098e11c42bf857d0a6906860d0824d027a053c5a7892b140e23440608936862f15042d041a191860c5a0cfc0bf12ed04be12688c30342067c151812f05320db40e3813d14ee24ea0cfc8c30342093409782a301a20a64069899f0c0207142508343033d1dbe0a78976833f034406980cf15ae051c0a7891f12ee009c47280b5033e240a300c8c3034204bc4e888b7049a034c067805d00d62312250cb030d050c5e250824c83430684097840107ee0c5c255837c862f0684097802d0902180419e84c08343034c14882a30342064409780cd0532033c03581c5062e16c20d0c1a1019a033c1c280fe8c0310041fb837c8947128c0ea81cf0ee9128e251876e834300b414883ef09da06842d044a383b21e220d0c291019a0a6406781a10afe0c244194249828e053c48a41a1805a12042758467098104be016812f034212041248b60834300b409788c3049a131c09e8147029e24ec48f8977021e12cc246846303420dbe0058470825f230c126836f116e04bc25984a1827a24ea097c36b133e18044eb84a1027a24ec0b1812f118a066401e84a28c0304f40a7893b08ae25da1b7c4a7005a131c14882a30322123408683f705320fbc30085a506de16c41c184e70b4215042a584710016048a1b7c2a3053214141b781c28c03129c01684c705220a8c0c8848d01a603445818401019a0a641f780cf0afa15e418485a109ce130430081028493129c12448c382a20932460c40107ee0dca02ec03d00b922d601484f0916303440668027011d22b62638b228917122c45648af82a605344a4824b122122b61ae832490670e1c08146e792b20c444a8830f129a0fdc1f783fd0afe15f44b383ad12d60f141cf83bb0e5514762a485a0849b09344ac4317870e03fa126c0cd019e030406280bb11aa25244798af504ee03f2124c383098105a625684c0805b05a428e802d129a00a4124402d8a3a22bc4b08169005a05bc4888027049323540608958805b0fbc200831706ce1474457896106b205a414882a3032a00b401388d5049202fc4a4424984922354110824d104d092646a831707de0ff44b383b5049100b618b851d02d2244401686e71222052c4a446e7819e04dc4938adb11e602ec4ac451d8a3a0a4415181950dce05444e646e7828e2484243813d029e047c49f897b095a09d45a646df81822712341c147123d0936066807d0fdd09261d28832834f18b447780bb1239068614f83fd08ae2cfc29a419f849a2cf20b4c29105460654231824905220a8c0ca80d10532034c0d3819f038a043c00f81690d05067e0b486df0dca100406883f701a6067c087801f06220df20b4c169168e22ea0b4c16902da24820cfc19f034206744a1419f88020fdc1f783fd1182067c46446e581a6033c03541a784920a4415181950802034414c83ef01a6033c4b088af12ca2444372816f06ce0c3c00f810f038a249c36f81a700d6230a124c2910546065420080d107de034c3738961115e22b448886e506ca0d9c187801f021e249c2358465027209244ae46e5922205bc06880d30dca0d644a6830f003e043c09b8926915b22bc4b0840101a20fbc069810d1606007c1b3894d11570d6434946e785220a8c0ca8b450dce0a645a581c3169622ac0b681d30dbd118e06880d308c51b9e5a28291054606545a5840107de) (ReplayFast.packedGroup 6 0x2c232cc4470b59194614381aa8423084415445b588960be42da461b89fe11c20dac4f90369183601186508bab028421b80ea8b9f0b1c044804d01c90c7618e84948a2711c4272812904ad13962b2856f08e1133e220837889870cc41e544a1856a2ac212fc42f04bd127615b8a5287ef0aec239421f887a087a122c2cb0489090e223824284831074120421988920fda037c21900dd04262478108891700ac48d447f858a2bf223bc42d1665094e176888f04a61692239c4170c35116e20b865b0c35113e208807f057a036a200c43f0c190fde17a806901e50fae05486648757173c075436d86f20fac22a435f886e0274075425f87a22b52124c44b05f21692122c54b0b3d090e27e85670b5909061a4838506c908b62b485ac843f10741c28454834f139432e41a189ee11c20cbc44d020904b62b3845a82330be433140e384860a0c12040218042038c5b189e080df01bc296410980520eaa03dc01316550176040807f0e8500ee23b831880670ce4245402d86ba1852012c00100f60094461803301a604bc01c80250066034c09788c3006200b2019c03312ba0534488403382a21a0a016c40107ee0df401288c3096600b4329803302a2051c481891f091a034c09780030246087c05a88e480670094479895d029a244424680d3025e000c45780b511a900b6016815302a22522016c76f12b90096012803306be053c05c88f2804b15f4019802501a604bc0018481024600b44b5814f027a26144a28777095a09d40964033804a034c097803502121ddc097803708020fdc017837c805b0094069812f005a23cc454814f027a23d44788777007200c448588fb00ba22fa016c3ef07fa0094069802d095a0424240812f0006048c110829f0532097c1fb84ab079e0a4406785a10cce129c25584670902033406784e711820e2407f402d804a034c09780030902048c1fb829907fa0f2408c8a070eee169432c827504f204b447e85a9007600cc016813d047225441df8870807704bc1fb83ef00760cf4419412d85460a6401881c702590466240802501a604bc0018123002604341518299053e0ff412c8109006204b40e384c708e2151429a4109821222dc4934109827a05044a440d380460462012c18f004a24440d38248804b052c0a38949032e00941518299048a29f422b402585320fdc0cb8aff12ca18b44798109095a043c240829f07fa25ac012857f093a16a44a883cf12ce14d418683bf0a4e11fc0694197895a043c373836c81a7197c39984c308e1009614c83f70afe25ac31688f3095a0a8c1f783fd06560c4401c88f91286144c09781c712b20f2457880250042255406983bd089e11541d688a0831f2d3c4938137122101ee000818f034201ec4cb824c80f70684240807b030a009c08f822d032e09e40f2422d8902061408f822d08ce152c274422d8902061408f807b0636008c32c854b09da0e0c58e41a1845a12844e484731246052c05d81a112fd128625686570372004c01a84a1025911ce24084ad00f60614001811f16822d3413a89c9018a25fa116c3f709e60484116840108e60cf41bc4473845a10041fb84f306f90d7e47a80bb12e50c6e015807a832f0a4414f824d04520614506418f8002265c18d818f032d0c6e03d80270636270406289768637054c46c80c112e50936126814b0282243a126c92b026e24520cbc977029a24520c7c1530296247a090c4ad0cb10466246818f0241034e46a83a1129902de47a88d9016e25ca03dc18508d100b612689368003271418d800101a601ec1a1802d124204dc0a5893f0c5a25ea069c02d1242000448689b3067a263a016c9c5005a009c08c402d81a627344e286df140e00b2069c10d01a2034c0cb89a30622007c4e28037063702ec483422d806206dc372419f892217520cbc001097601ec195834280f7271403d8119818223a203dc07b124200ac4e280d1019a0314046821f12f501ee48689b300020cfc4c7403d8f9a16dc3e74001800200f44b0891d006a241c0a88147029e2734490899f12f500f64e28997005b03144bd400186be22ec11689cd005a11cc4c984cf1276231c01e847706160fbc200836705460a44066819f0e921a340cb8027023223a43cd808300f6000418d493b81a6033c03581b7028a24fa267c0d101a62b5a239c0d301a22c0c490822d131d0d7e11689cd099e08b44e6835f13460c4406880d31286007c49f810d027224821afc22d139a0334069835f1276013c0c184729277008436f44cf804611ce0a6892086bf24344d9846306be264c1a7822d139a11dc24d832d0631118e1518291019a034c02880550046064a196c61f0c4e0cb2116c93b045a24fc09e813712c22484011818308c508b648689b31276133c4c9829107de0a7c1fe84ad08e60c444a180230042130449088e90906277411683b504060e944294473895a2d3449d847312c2051c0a7892112f6008c2438275024524ee49d89a3117612ac20082a305220fbc5ab84c106ce121c0cb80cd033d24ee016832b08e624fc594862915d203440698141026e25ec490857f160627144ee83cd132511ce20083f708e62d041be490d927624324a1c0d101a6043c01c801e921b24341fb840106fe0dd249dc90d127624841bf840107ee051c09b8961127e00e432b8378921b24ec49080d3019e))) (q (q (ReplayFast.packedGroup 6 0x74c093865104b10a26132828886df0fbc4cd8024826704cc07f428983d20a2409b8258851307a415b807d0c5625ac102425985ca071e04d894a82671e8c13882eb08921d443d187eb04b217d409982770f66071c16f81e902aa056414481170efd04ce3f587a30bea0bac3a8879103a609dc3d981e9024e0c0c2db87e902662b4a12cc7510f461fac12c87b303d20dbc0ee83050efe045c2db89770fd2101420985a10a921f721b7c7a30f660b7c0e482eb019e1d4415b80c90b16077c3c882c109ea183c093815500fa0c1c2db8a7f0fd202442c68425055201bc2d042598ea21e8c3f5807d04b2077418383050efe045c2db87e91562296450c425983921fac0ef85b70fd21d440d387d5082e1fac3c884f505821e8c03e82eb056e1a7c34e82771592147404880db04b228c42ef828707e217f44bb8209022a14dc2cf84db115a11c4253836e95ab2c544b987e295a7176c2fc82b700fa127410484050a6e1682566cacf1635296628e80909297252c31540e9959e180c0d980e9034608ea2fac2eb06120b1452c425981920b8c2c5851d0fba241c2ed85dd0366079c2fa8259086a1f8a52cc5b70fd1208656682a88dcf208437349e385da278a166c07305510626166842d03122afa406c2f9019a163c168880c80e709440394a2d94b2048c246859e80d70054007806a86df288451681391431067e0cf849106dd2b2627085470b3d14c6536850d14e101ce039853103e92b160f4897385ba25ca559c4250759198e1668662928b0b7c4a24a7f946229fc5104ab1946e2b2c2cf4a838ae202b253ec2c513470b9c4d14a7b858a14720c4c18901c9070e17a81c294ef02a41db4a6581520862529c563072e0f1233cc081162d17d633c85f50b56155c1424a1b82ae0ad42e4486f83d2099c4374a0b857216621bec44106fa133a4f0c26704110f2e2b68335079507e62f785c903f205c24eec5710b050c5e167831693af0b3c154461d84c618724e8c1a30365273624684e692cf0adc4b3898493932d6c24e49c584ce08fa4e0c5dd0939174615b80c90bf217fc0d985d107b61272144c07d056e03244bb820507b60a224decae5093925de15b807d12ee12724c9c2b7130a2b944c943998a660e640fa41f383e6095a4dbc015000e01424d9c2670409251621a8944810f021c2d541a7859e069a4d6c5710b09268e13b83088a3b109428e4285850e079c14249678106259a4cfc12d127710a449d499b89a22bb24cbc2c50b4124ee26f85470b39184e214865d0b42136426f8612895712ac23846458a921672239cac50c8a11ca399c1e9065e11ca144c5fd05110a5e1798732837f24ec2ef4041837e01020b2c16503650a1612b81250355070e30181b302aa086403480990386049411d41b1890e048a0d7c1b1052d06b60d78285035918761fc861c9327020c57c498f890615524c5c41909390fe61fc82fc8a9b15342c34985856e104c04180da8bab0b742ea497f82b20bd40e3497b8056282a4bbc5df0bfa08124b9c0a1086e08fc54180ea92d717f42f5496795ca0822338c6710ba212724b2c54d08e125860118a5892bb0c5418783ac8c3713e430d437d86fa0cc41c549598006023a4aac229004e089a4a8c43905ca03aa320c5e50c8122fe243858686f706e4585437986f222fc1c1837a929b0b5417e4821813e026c41044e9891213a222cc34d08b1252e541823a9293123427449458ab616aa481c1eb0a9e151428944fb8b262d62053c4fb0a0211c2051c45d0389007e05380a3003d071e0348219038e00d40e144b3857e240a0e3c1c7038612cc5a644cd85962a92020c0410999203656f842d019a2afc40684c700b1012e21582c90095250e1cc8402927f17ac49dc5d9018d09661788258926f0bcc564492b806e02c246ac43707a6235220ac41509a61662491c30905d603fa463c0a9118d04ce17185f30c0604ca490c2fb020d24461c68910923f077c184491d81920cba48dc3fb07da0eba0b9c5e10be205ca48ac44b15b1244631983a8875710dc1d549078826241a486c90d14f62992486c145029a2952485c4130562241e03f80da901b16341248059089612bc406490385d20c2247ec07f162d23ee17481dd061123ce259850491e3053c0a8813d153523a615e8ad291cb0e5c2b185450dc923561c783aa918f07ac12a48c3959e18aa40bc061102d23064a5815312bd22fe1a4837c9177252c0a089288b9f109c2e74225844a154404748b7813628f2457c39b08050686223824303422bfa454c6030bb522860f5856b04ad21c653f8afb0b5d08f62b5824883530f4c56a4133847a0a1c0d481ab00b616a409980f2847b08ec11e80990b5203cc02d81ae84b315c4054825890df026c11f462b88722c6a095cafb0c5604ac01a83ca90cf152c23b483386620d02406cad9012d00c617c844b14fe00c42da477786b22aca0aec59302ba0aa23b7c2c70236153c11347338ad6278a331c04d0cc5069608d854f045501860328060810f0a1c0d2823c80c7019c031404b810e012a322c5f10bc10a760428087003d04ce04c80e280c3018400f4031826619140188118851f0a7414782268dcf21bc04e880c8dcb07bc29a46df83de1514589468d8a9e1602331c42b01c907160e28663038d1a0e56f8867055119960118a1a8cc700c45a6465f802a) (ReplayFast.packedGroup 6 0x92e125814502a224bc4a781b1113a266428389948497054c01e85910b1a092c196834f89221894110891b0aa90cb601e803b06560d0c1f683fb075a0cb444e858d0b1e05444b4839f113216dc44d432d8076126c28a832d13bd092e2fa889d028a01ec49685070362260201dc03d0076270a045c93d028225e201dc5210c8e18a4574803b0a2a022c4b1403b8b261634246889d09ce0d3c290803b129d06c62c9858f037223ca045c89d138d009e013824a80f7054c4be403d807a1ca42be83f506560fec2ab83c5090e164c2c883ed021a12f4238807b0032002c0d8808b077e253c4ad83bb0e560e841cf88d70c4a25a21dfc3f506560fec2ab83c50d360eec1df8901027a053c49c862d12e915f6394803d090e164c2c8810d097a11c403d800b03621cc42be8737030e22ec0a7813d12591cde44b814f018a256a398c9cb0e622d3413a80c5130d1cc64b6813d128d0cb619683cc8e5309b444e803d090e164c2c883ed021a12f4238807b0032002c0d8808b0e6e16342c787290e7a1cc42698995138e0e841cf88eb0c4a277a39bc58d070e16dc2de8736807b16342c7803c86c7164c2c684e684db0ffc1f6889d04da0d9a1b0c3ff07da0d8c06983609197122c30a48c18306043424988af899e24f409e895e89170ffc1f6831b09160d92255c6250955060e08684870305133e2c985910622133a255c0c111cd060e2c98591062212aa01fc023030600fa0a1c143128122b60628938913f0d6418c489d8b2616340c28948912f23dc05d897490ef164c2c8810d061e124c23842d989ae13543eb40e985b20ab40f482fd01d2185a434c07f037e241a42cc0210952130242bc2cb083e2a92418c2ed0b491fce04d8b1b04ce24fa332c3491195187611089608b3b15c4055448b8306122a136c1830cc9076e08b8132804322bc2408487097e15e445681db10ee2afc1228173036a167c49d87f3108e21d441488730106045c02284d7143a00844f941db8af215f425f848709021214456885704da076c2e3861d1182045c42c81b50b3a107c418461d8af212fc24088ad0b8e076c2df861d02e6167420f889690b316fc30ec8690ad6227a0edc5790afa12fc2438481090a22b442b85c704da076c0b981b50b3a107c44b8831022e23020edc1db0c3a16fc44f461d85aa0ab42ab8569113a027c30e48578b8e23c442c866b10ad23c612287cc918329cc533839f14d522be2bc84bf090222b433f87cc8c1f0afc3078308915b22b425f85c3043e1f2a456c4bf115a134c3e348ad8afa121c24088ad115e031453748af829604dc54e81870176292a456c4870afa15e445688af0296165c54548af8b2e2aea456c481090e15f4544814b1571003e00789588cf7106c33d48a181b218fc228467f858a167a252c407085e129458b466988362b422fbc8e916b603aa2e0c49d16b60d7a205c40d080e1d34205867d0cfe17dc53d8747024a17043aa433785ee16ba0ddc2b701b5047e19b81ba823b047408f800308ba2d321f9c275114106d61678ac882bf057c0da42a3856e0fca148c2a3004a1344148819488b70aec22d464d806e1932236c3d710e9109e213846c811715444ae808b101219a41d940dd85760372437c1371521208e2188433085e208a3bbc3f506e9197e21884330ed9194601a8b348c8b11041e344cf897211c219bc4cf066d12562a7811b0929183e14a828b044d182600a800700a5023e038808e8bdb04342f64211921a08444af8145125117d62fa88c086e70fd41ff83728817102c20687528bcf109c2f345f7881a10243a545f5829e05444bc426591e209922f6c1110325179e554814b14c516a626880248a87102420387d08a63050454844f38906121c113447387ae0f54440446d94c604dc549444983da0a840f788ae884f051c09e8a5a8447185411143f18816103420487fe859b102c20487d684470ebc11183ac84ff1ddc55b421b8bce03aa108c21b0421053613f83f1029a0b321f8c15304fd0b360a28a5684ff09fc0a58137153509fe536814114b909961328a8f02a62a52132c14502822aaa0b0c46d02c1081e52080b51451071e006865e835b0fa429a41ab930a2d6c2ea40e985c2032c07441898a8625920b9c4250c8904ce02284d702e60fda092c243088e049426c8528824b184c4cf828b0b4903ce02284d708e5016e09280b3088e1e440e987a305da16942ab888f09e6163c49b87b304ca07a416d812714c218242fb81ab035a05540ab805b0efe0b04079876903d22b52079c0cf059a03ca092c7a30fd604cc0c4820705861a7434f87b304ca07a413f81dd05d2071c0928ae30b6e1fa42168ac9062e029a13fc7b303d209943c88127038f0b7c07a81c70ed1082e23b8a8d157d081e3bf8117056a04cc07a876903121ecc0f4826505be18ac2f485eb0bf6181c103820510de14dc03c80810ab61f743f1842715a1062609982c313460fc40ee879109ea0b8c0e4813305ce09c416180cd01ea1da421c85b70fd216342168477157e062429b817d09b60aa40f380790ed21e4434f869d15920c5c23884490bd217b42fd85f70412082c13f8137035511261af80eb0fc602641e543f182660b0c13889a303be1dfc08b82c30b6e1fa423b8abf15621224183869f0d3a15040538a710a6216a42bc8a7484b318ac2f685f709ea)) (q (ReplayFast.packedGroup 6 0x2fc50b407b87021a4a00ec00b08961134083819f003900f6206826c803b170c1854019857e22f2009c07d03d225dc5088135141d002e00584330032111c0cb82ed126e20c458a855700260b84344869b1636026c1ea83ab159e0f642814013888e065c418855701660bb458a89370032002c219803d0dfa1bd456783d5013a0b74324845107b20eaa005c44d020a113407f82c305da2c5436983d5003a004c056800b013e1b1c2b58b0b04ee268c32b825a8017007400585c30db2219c03d86c301261b3c0408a16807b0bb414b80b300790c2e2e3872085e70e043e34221819e0882153c2f916290a6e04087f284db114431f82a2849f0b842e0424b813e21a2063c07d018d08862c789148423261431c83a883830bb458a41bd8136284a0dbc309052a154411440e585a203920c3c2bf030d06c621484cc833f1634066842d15b1061e0f582730451060e173825480330c44009831300320dfc22380b3163d058e17983f282a301fc45041498d220e1c188830f0681050e20f8660823f077456e410b829204d4550408b85d22c8203dc549061e0c545594047858a10a42d0403d8dea1afc2ea8b150df900ee22e846709d500e61d78a81076100b620f8996805700ac01d802d12e203144d7402d807600ac4d7803912f607dc43b849307da0fec110802713760ec447086230746122c4ab802d136211d401e850f137100f625884af133a00f44df402d8056022c01c402b807225ec016849300561544580403f8ada0f12016c039005a124c01383ed07f60ec40158b00805b00e4016802b09262c02016c03910ee25ec0fb839d005a0cfc19c803f12f225d44c1896f08ea00f44c384b7028a24b201fc039005a0cfc0a9803e805b161c01c802d10ee125c0c184a7095212b4023896f12fa25d44c08987125a0c342628b43021618a44c184790a4e2d22023c4ad028222b201fc0c5138500f62938b43165a14fa01dc03b007200f401f80470306230418d89ce808f00e443b89a513420c6c2568953027a24c201fc039007a00ec01f89a50636067a01fc07b06fe00e4023810d0072124c26784bb007d01ee03d803d0072047c4608953029e25ba08fc16300f700f401d80390926043418d89a512fa060c2678143139d00f601d803910ee00f418d811f12fa01ec0a089cf095a250208fc03906fe011e24580470c4500f6195837f0b2600e41878591092600f408f815112be22ec50388d70182256a0a8c11f027a24f40a7892d140e234c0608938823f12ec01c803f807e25ea045c8770306061a01dc4d106fe00e443b81510116230401d8345023d022e01c837f0916188c02388cb02a221dc249810d0116060c01dc4a70075022e1a284cf01150546268837f007221dc25d811f06660d1208fc03909260ffc1f683fb0c2a0c9c46583650bea18740138376808f00e4249802b07da0fec499403f854a0a9c14d85f502a2084201dc37f06e500e601c851b007d00e601d8183007e0dfc1a3803b030600fc1bf836107fe011c19689cf028a250447c84b90072195c0db811e808f011c01d8183021a257c4b18145091a133c49440478076060c01f837f06c205441df89ce807700ec01f80470a362692023c03f06fe0d841df403f849600fc023803b0b2616441f6858d07f60434127898913420c2c23d848704da281c0de88df076a26a40e083a50c3e0d3c0d88470869f125c25384a9095a269c4d58931098a149c08585ca84db00ec1a784bd007625bc023810d0b22164c2438471007626240a7895304da183445588b2869f2c3c4b784ad028224c2127c03f008e060c125824f0a12274a127c36b007d092e01f8515008d06f62c8858d069d058e25d85f4808f00ec02389a502c6268444e819f82a2254a0b1c89d12a612341b1813d12620e0c2d84047821a060c02389cf091a2274457404786d6058c44e899513b6126444e85930b22043403d8145128212e43108653033e08c4127890913be011c4e383bd0abd058e152829b09362bc447c403f807604341b0899d030626c401f89b5091a0cb42678957027e24d201fc03b133a060c4d8803f126a00e428389b90cae092a01fc03b133a060c0a289b0807700ec1b0803f02c626c40de832d02a2255a0dec03b007e058c4d889b5037a141c4dc424b8a32255a0dec03f0076058c4d8832b07fe0fd412581451269058e01d832b06e600fc01d832b02c506c62cb872c82c7164c25383ff07ea163c282837502c606f449a813d12ad00fe01d83610656164c1ff83f50b1e0eec01f8487094e0d8c282837502c606f428d8963027a250201fc3bb073e00ec1b083bf093e273c01f851f12bd00fe1df89cf08f606c449e83a1007e0f3445c449f8776127c0d8803b06c20efc28b81451281127e01d83bb06560ffc1fa837502c6126e0a2815112510f3624f889e877f164c2c689cc873f00ec1b085930b1a0e7c4c88487077e139c4ca43bf873e264401d898d0656164c1ff83f50b1e142c28f8999129e129c28281bd06e90eee195803b06e50e8619583ff0eed0e7e01d898d06c2148c4a7832d0a2e2652196c5930b1a12340c284ee8497058c1ba4187894e0dca01ecb2306e500ee01d803d049612ac01e824b132200ec195834307da16341fd83ad13aa0e7c1e688990c3e189c5a180bb13b224140c3893d027a257c44e8597139d) (ReplayFast.packedGroup 6 0x1b8c37486ab130a04be46185da809f013c09780130b1a163c09d873b0b7a1cd209dc04f0b1e16dc352412f809e0a4c45e404f83fa04bc18182bf009e063c370404f8586002400b816b009e04ea0b5c10f021a05bc0b681fa8277043c086823702d6054409d89ee846f043c08689f5026e27c2097c111022604bc1544233821e04342f341fd804a07f456f413f94b604fc54341fd857e063c34241fb82a2050452a418f8606043c086818f04e205440d1c137151d063e087810d028e053c0a841838ce21662097c0090022005c066804f025d04d60888113058217b42d482a8816f17142df873a806708cc38f4013833a11940048111003611bc08981fb01f603e404680130aaa00cc1838305060202dc154858f03fa1c44385870f0d5e1b041728439034617dc04c809b046e1c12019c6850026006c00481fb01f6023401982ff060619f403e810f0222044c086818f05520c4c0a388ce8067006c004808d026a1ad40d18032826b01f4019c10f021a09c40a88a25026a2882009c01b001207ec07d808d01f206740878011022600cc056868504821aa436b86d10832092c00986c504ee060a009c10f04ce027c009424b860e0c1411b80870d89090607c803301f61a8434c867d0832170417282dd0d4a0d84343423988360e0a11bc10f0226060a019c41b08760e4411b845500660eba11bc43b0022006c534859d053900ce232800900660ce41a58241064908ce2db872284030f4c12541fb833a06f634585c50d41068e03f80810d5d067620f83830d1d066e1c4845482e705cc2a4835d076503be04c8950810f02dc112808703361c1c0778adf0b1e16340d1871081df0674043822503361c1c357826b0036002404682f90e22162c17a86f105aa0ac4064810f01de03c40de870b00fe242c5108a131412176c11b89d0837b14740d1c5bb0e1d067607e819b844a021c135801b016e043c08880110226066c15482eb05d202ac36081a30de1066e0cd858d0e1e163c0fd87108337004400d80ab0d82026c47b408784d6006c0048225011a02dc043819d0d66066c56f858f0b1a1ae42db86b6833707a408780110036043416982eb05d20bb405586a90d5a1ae4065809b0c56162c5098a3d147217a410083010b92066c51f419d810e09ac00d80b7021e04440088113033a0aa42df86b905f20bdc05586a90d5a068e04d8127147906762c7858d0d7216ec35b4087822202dc089801b00120894046826b00fa2374154810f14420adc06481e90022021c0de819d0156284c04d809f04721b6c11986d0833b0b4c0878a2111b60bd417c80f10e0628240d1819d0b9223220dec1bd05d60be439141bd8022006c0558a1301361b6c17686c8810f01f400d8009044a02341358111016e044c46e82a905a6236c15b80c903d211ac23785a70b7e021c0de899311d216e42ed85df159e06cc2fe862b041214dc12a86cd0daa19a42bb858284ab043c14c8a20810f09ac00d8009044a023403e88db021e288408880b70226237415485bf05a60adc06481e90a3a095429b85a1080a107c24e85db159e19d430181b30c56021c14cc2eb05ea03c437b81a31411021e169810f1442004400d80ab0d921b5450982e9086208e404386bc84ab0adc03e81e90412259c2fc871d159e0bac31586cc837b004400d871f05d602ac0de86d6846715a451941fb81f216e438640b78012004400d80cf019a0894046825501560a6405b86c1013623d446680c311fd02de00d8011019e095405580b7021e04341da81fb11de08cc48743b591a208cc4664299803600440678255015600240668225011a1ac4382807d11b2233405e88e284ab0a64067810f0022006c0898254844b002400d8113021a0894113425584aa2a0c12b42d983d22712028c2d90ef2134c3c0400d801a000c02843ad8ace13fc19b4097812e16921b9cb1706e60d7a1d2c3310c890e7e2b48541031a0e7a1bcc34906f10e8e21f883087430ec445a83ac873f110c2d64383870e19521bfc93f01d50dde21f841f0b4a025c57f42118826020c1084375813a23521b9c6350bd5063627e84f7045905fe0bf818d05510dae2238b1886cb16841f383ef0b4a2b7c0964363859e0c5c0da8aeb09b608b204bc4af15d6131c04b43618ad6100214ec43b0bc5086e219821b08a1002e005829c824b002c09241898016062200fc00b003d0d660058612869f002c48140a78016029a199c00b0c35068600581a0865b002c40b40638016018a030c00b00c10cae0058682825b002c09643278016144a18dc00b09c9094e0058252862b002c2d140978016025a116c00b08e1080e221822c83ff09d458241fd805607f448b892503fe233a0fec8ed03fa080c46e4313805624a409b891281b301fc06c430d88e60c32188c00716750c3e187831114060d4c500431186ae0d64560430f958e28141aa8ac2861b220c1e9888684b70b9c12d430b84e62c12152c2e903ba2b8a136c2bb120d096e139813084430b941af419f80be051c437415194ae04f452f414984f2152c30740f387ae0542045c2bb01e501ee01582a5052607740c9400b82921a7c2de81490d3e002c353401d83ba022a005c00b08960be41108405003a08f44188b150aae067c53d842900f61a6c21783d508a2192431d825b013e1a2212dc25f0d2d067e2e186a28127)))) (q (q (q (ReplayFast.packedGroup 6 0x664438812704d60554183817105320e8c1b087b101f21d9c11788b682ab05c414e81d305320d843d8812705da0b040cc887105b60e8c2c78019046a06dc4938a1f02aa208214ec29902e20d843d882db03321df40ab81df046b0a640b880330fca0af420c80c90b120bb41b087b100321e840f4832f093905c614c87e70b7e1efc0b8820d81f61d3a0b8c7e70b6e1f9414c817110ae1e842df87bf14f61f6c4c285db159e083411a81dd0f1d08d63f385b70fca0a640b885bf0f7e03e43b38a7b0fb6215c3d089850bb62b3c4a8867508720b9420f82cf0b4214dc27a85ab053a1ec40f4823512cd0a763f385b70fca0a640b885bf0f7e03e43b382e514f61f6c42b87a1130a176c33a843909ea16ac2ab8acf041a07242f9841f059e168429b827705ce05b41388966841b1f9c2db87e5053216fc3df80f90ece10e453e820c82e31f9c3be81710b7e1efa0b8c7e70b6e1f9414c841f10ae1e8414e874f03ae05c20dbc07900fa01fc3d087db04f206da14ec0fb05331f8c177829d0fce0bb414c87e505860c160da8303888e0a4a161c77d053a1f9c0d682c30e9e0a743f382990fca022c09287d285871f8c16182ef8b8e1efa161c29d0fce0a6412387e4853b16f43f142998b861f8a149c5a50ac20432142c0f70ecd0a0e13c84b284bb090c0c4420d96361ec20d6c0b30f1d05c616282b714f62bb42d087db09a214dc0418985022e17842ef85f10bfa08340b8418d82360c720c3c551030d05ae0b581ad03190966176844706d6043410885a484ab15b42b1801280e30c84191818d04aa04041bc85b480a7010c03c8016802b111c216858d019a049423b8abf048606242a08547033a05ac201839b002a001c0388053002d091e216824684ab19941ca806084a7109409d424d8896025a123c4470275090609380e2845b10ec12e4225856209bc32d849c83cb107c22a41e385a205920cdc41d033504fe15f8b268217042c09f41bd893a22a416c41a389b2004a04bc2ed058a10a404b41a1834201f404087fa83431fc403f8852833b122426480128013002412040978012025a09dc00902750636004818c831300241b1416b80120e7a0b2c00906ed002e004800a824b002409241518012062200fc009003d04b60048358822300240b240a78012029a087c0090665043600481a08203002419640638012018a030c00900c10396004812c81bf00240b540dd80120c6a055c00904a500ce0048314802700241164011848e1682004c009033a004417d8033002620340824013802200240ce892080231a2c004858d0156037c17382ff01ca09ac3434009815606f400482c101ba004c06e80ab037a039400482c106120b9c2f684d1004a044413580110e31037605581bd00120b042f684d1004a044408081a280670bec06e819d006502ae08780ab021a0542087c10f021b02cc086410f8d3a02ac0878032821b078c1838305021a004c34e410d821a02ac0a8410d821a078a087c307060a004a086c10f021a0c1c182824d0221068e34e81518b8616f439d401381f60894009410184f2004a055c19d02a202ac2c68101020a078c17a8ade815716340554151860a0b3c0f240e5821e04340a880e5034500fe1c88441066a00fa125c1dd12fd09061628358846f10a425a423387261992108c0210a9902c60038003016107f605a8a2a82cb09d40b2417f805605fa06cc41301b1006e20d801a83f70b0447d41f985ce0c2a0e5c2b503f1063e16d825882db0a0c142416b85de0c9a0b2c2ef069d051e14f844882770b141768097812e223a09ac3ab0227155c4f141118222044c2c782ed055104be2c689d681cb072407240b785ee0aa2019c0b700650396087810d028e054206fc1350011037634e85c70b7a1c8a055c30106de2b7a04ac2f1118d021e1c7821080af10cc58d404f839a116a00dc43b08a9005e21680e48013002413c8017009e0a2c173808702260434113855101f608cc34a83d70d39004638d85b90e2d002602782eb00120ba435e86bb0d820b9c00d86c480130024008401b821e04340e58127022e2952008c04f05da1a92004c009009e0ba400880170d02043c08681cb024e295408b8684802f013c173868680231b7417382e90de61bc42c580cb05d6004400d80ab0136005c2f48950802f0b9c17486f304ce07a415a82d30bf6172425082ff147d002602782e905ce0bb417582d30012005c376873b0e1e1b5c38c816b0e01005e00b804f05d20b9c17682d30b12015c0658433012a1c44377871b0e060ae40ab81e90b9217a458d40958b72005a02bc017009e0bb417585b90db5005e009804f05d20b9c17682eb05a61bac39c86d50e2e1bfc0b5870c801314dc23b8009002e013c14585a10852015c202801b14f6025417482e705da0bac169813b01ba1c4438d86db0e061c9c35c872f056a07a4065815701be011404185db114e06ca06ec01b001202540b286c10e0a1c243578045025e03720b2c58b056a059436586cd0d8a1af435480df03d2055c48e4165856a162c06581650d6a1bec38a872502ae1cca0b2c0cb056a162c08681650de61c4c358815701be011404185db081e27920b2c0cb056a162c08681e902d61ab437c8985010601142ed89e502ca279a0b5c1e90196162c50d85e90c5504ee02782e705da0bac37786e10d76) (ReplayFast.packedGroup 6 0xfc0a8417b80be2c441bc805f0166113408284330702007402f8285058a1634174840902f619bc0668abf08ee219c01d85470a820cac305828282f700740b5805f050a0b1453d858d05d211342b8827714fa06bc30080ed0552079c2de87a70fc20ad408b8271040505ae2de8782829f1cfc0228756827b10cc0a7410b83ae076a033c09b05ba019a051c2730145017e02f81c1021616f43ca410b82160b3402f410b80be070408540f380fe03cc06c83df07ba17842ef86310c6a0d6c09e83a8821716f43ec85bd06ee0a142c6801d00be042c066842d01ea2afc23b8a7b10ce197c01d85370a820c7417787a7088211440ce80810c962444201413d89a204f20a7c3d70535052e2b68580827f09ac120413d8a6e19fa09cc49d104d048e2a08012823f1d54022878282171d54045878281e30adc19c4071819e01c2076c2e7027d03a6197888c81c3007402940a383ba12ca03dc26301d101ce1ea84a480d309ac0c74063887a0db202fc5c7089a041402f82a700c5019e03e85f680c70e04011405f832e017c153832e80bf171c22f8abf08ee1224168842d02d6163422280cf089a07842758b39099a0d3426384cb06fa100c07680f1069e15c4261846d0716128c55640498b7a213a011c5bd10fd002e0058016803b11340b58023003a077416082e9061205640c8824b01fd00760b5802303ba0b044d1816b0046113400e806901fe019c220860103ba0b04174830902b209e41a7804900be0a940e284570c42117423383cf09ce2bdc097405f82d6008c16082e9089a03fc059860102b214041b8828480930ba40ee81590582047c03d81930092038403180a302450076011844102d6113430081dd05820ba41848159114a007428082e904f20d3c3298621078d009e01283230521008e0b5802302560b9c2ba844d0c020b0413b8027063611040394027804604ac2ba8284804711040b582c100be11341c981a7036a008c1988a53004e248c132814b157d009e0b582c100be0e4c0d381b500460cc453d89a3038209e417f8255066a0d0c311831d07ae042a011ca7b089a0bcc1c5819f029e09e40138a2d0046005c02e8a23027a289a02fc44d0c0205ac180830708820b041c981a7027201cc22682f30716017a09cc601030a05ec10b859f157e09140978007027203fa1c9c16b03820a121c4c59308b10b362a18a7b05990de62de876c83e715cc0f9437787021f620c8c663009a06421b8c58d157e10b41b842178b1a06140bd821714590dc6008820c86df131c2538504842f085c2cf406388820dc4031429983ba056416082988647134423140f3881a03ca189c5c310bd0a6608f8323032504e653b852c8217042c5318a9302722aba12ac56304a9053e189814f0a6109562b6857b04a9052e26d829880bf017c0a58137152d0d2e2e18844866b12fc25e8aef07fa0d2a10bc21705510956106859e80e70cc45298073097a062410683e90b3e15e419a4073836a16142c385710ada09542a5815d069601cc1d2424b94ca092a1b1c1dd02b20b0453c811e832b0b040ca4345868a0d040108328816b28d405a8a4c866b160c2c2848306690d7612a8584866b11042c283c515de0cd4260419582b207740fd81918322009c0ca848d03210d66295898e869f0fec1cc82a886970e5c1cc815d00250ce60f4807d13c1080e1eb808108a208142e9864e82d70cdc2e385bd0f8a2c5414a82030ad205aa19bc5c70667170c3e1432f8b8e16f42e1889082d706d40b5825c862f0e444044063862e018a196cb3d0b650c9e10682448647008c59843218e921f244c2879a863b16f43f0431b8b7a1f3a18bc0d11285017602e874d00fa1e7a18ac3450682121419440b78b1e056405b4313952e04f4553430b854e0412177c3d70fc10b0e1f48a3a853b138c26e8012853312f425f801285270e5c1e442858b7a170c3f6410f885a043a096c5bd11450056168851d002903960da80e4821f0a1417b82d1019a1634433812d08ee2afc2a085470076043c1958b0b00de0a0e0fa8609002d04b61688477127604b42a08282850b06d40c483170507043c2b38336846b10b412e42338ac2043a106c4e109b6004a0a6c5c70299063622382930b4a0084271854f031907362c188590b0d06de084834680e3163c2258665072a08cc17c8070830305ec0c082a8817b27fc05e8a04835b104429c8a0a82eb0b7404d817380fe17da0a6c5bd1115046e0ee8282821b00c42258b1910620bac13c810d004205cc08d814c82e70bac0b8c1df00310556093823a8197096c32881f880a7032c3c780530efa05543df81ad053205cc210825d02e1032e0b981550f7e0a640b885c505ee078c3f2405382aa1efc14c817106c21ec40db87a104c607a4156817305aa073417e86190bde17ec02987e50b12286c065828480a70ab423b8abf0a6e1344104805302e9074e167816482e705543df829902e205cc2e287e5083e09720b9c77d0e9e0a640b883610f6205543df82d5087e06dc3d0826302e61e3c2e282f7161a13e43f285a501ca076449d845b0fa505ce0aa87bf053205c41b087b104c607a415880c905aa07340ab845b05fa1f4c30b8619036617742c483db130a06ec3f287db00f205cc0a141b782aa1efc14c8857035b17143f24155853208340b881ad053205c417683610f62)) (q (ReplayFast.packedGroup 6 0x171c06e4119813e063a088c5c3109901260b7804880ef104c47e402b80560602021c0770085040616280091276197426c84bd06b9038608f87d8812f0dec0b1408582ba1f4200ec14503ee061400e404b89f6044200ec04b008200740a2828505da00640a2803d089a180407f80850b9e077a042c42b05da1b7c1dc808505da05c2042c663010a0e6c044c58f088e084a02cc5c703ad0076029805903820a140d8801c80e309d44d64059802e171c02c814d038a219c0d887f701c2022c013882c80b300740d88336802f016400b85c31071005e00b80590b7a049441d401780e20bec02c8041002e20da038c0590b8e20d202cc5c3028a1e4a025c041032d010e29981f48083012c22580410b8e01643cc8043012e01862e187a480b303d43cc404b808216f43d34041808203d4025817b0086112c17c827906d620c40c685670606216414e876f034a12540f680711649012e0bd8041057e0be413c891e808305ec2e3844d020e112c17c858f089a20340c880e9060600c4020804b00790106406803d0a9e010403880890765012e16480cf00960d24215804d0cc6173c2018085061a051c030839b02020aa4230892b166e2c041b3817f02fa109a020c44b0692033c2c7842b08060b2417c81470552058408c804100b1058603a81c702c20e6a0b7c32f085205ba0bdc0c703620a120b7c4cd065d059e406810682a7010c40680c6828b152c26684770852010a074c23d01d105060a2815302822a8a0a2cabd028a2a72014c029064900de01b80ac827704dc4fb412d825a18f44a24139840e030405d8a10816302c4278412f939218aa096c4350325048e15d8ae6821b0e441d040d785aa0abc17e8619019201f40f485fb0bba036c06b820504120f6c0b78167039503961e988688157185c1f08acc814f0af429c898515c21052047c1d908b5009e0da82cf04860c1412e8295004e14a4091859e804f0fa426d820d0b36039429a402385960592008c56503d615143728a8512aa023a003c02d08fe1224162841f0b1a0ba40ee815903f6009c097801101f60854053802303ea001c4db836280e70e1c41940578ae2254404c822c807b010c063803d02f6067c059812d01ea01cc02b85eb0c0e026c1a584471062155c09f40738b86207a021c0c7007a007403980e1021a0a5c09680ab05f209242ab85c7081a0f54430809f008621242a9815510f220ac12f864104d904b62e385c310f904362e387f481c3171c43d40cd84d207441fc813e808712742ef85d9031e010c43040ab8ffa01ce01e874b021a031c337844b02761014124855704a600f411e80e1019a2c64039854b048a09e405584810b0d01ce03985db0c7602cc3c687ad013e0b6c0de825f10b9043606380b3018e19bc11e810d0cde007402983d507e2031c01e823d0626067c133809f025a04e20cfc5c310d9063e133812c82f70a5c06341398b861ffa096c19f093903ce04f809d1015031e01e818e814b01e40c340738272029201ec5c70079010e13780c6807b007400b803d008603cc406842d05a211dc0a684cd0a3a14dc1c085bd00e503ce01e833681bb170c3fc404388be00f600b80f5003a005c01e80430492155c2258253081203341c0823d01ba038421783d508a21924325863b0bba05740bd874481c3007402940dd8702094c2048053085e0f5422886490c96177431980dd02b90336175830480df16f43aa4043807a010c53d838101e5010e00e803d025a1024070842f070216f422886490c9617743198a7b0eaa03743f0403d802e03d400b801d050a0e042e1803d00a61d4c204842f07aa114432585dd07ee1e0201ec5c3070209242ab840900a608f421783d508a2192430187530f6a00f404f826b023609043c94017837e19bc101824708ee14dc1688409003a005c4088381085e0f5422888670a3a192c40181af101d005e0df866f0406091c55f84770912134416880cd0b1e102400e8433042e13ac26584c7070208641ea809d08a2086c324864b05a618ec31785af0552155c1e083e306b6010c00b8b0b00dd086616888670a3a2c2c4258881027a218a10bc1bf0cde08d4101c1bf0406170c3b54203881200741c085c300a60f5404e821b05c20b7414b80b31079076e13585eb0c0e09020ebc5c3102507162e18888837f0074142866f085a0b4423b853700a616f40df851d099a0e0403941bf86ee0074142805308ee14dc096882308121144325863310ce29ec20487e10cf21e9a0d7c6330cf101ce4428073109d067e03e81be825b0f541eb814d14f604b20cec09f013a201a0c9c09f0ab606a20bdc09f04bd00f61ea842f007a1e920aec74d07ee1dea0adc09f013a1d72094c2db02510556163858f0a9609140da84db06c90376064838f120e036403f80dc803f07ac17880cf025e056c163815d003d04a6135815481bb0e9c14083e480e70204039405f86a20e9a011c8a5054a0a64094820c803f09d42a5876f12aa037400f8130803b171c02f801d02f62c44011418f8b7a1f620bdc5bd038200743ec4139893a09b442e40a582721fba00ec38100be05ec17a80cf089a063c00e81910b1a08645328107014a11dc55f82d10a8e152c2a0803b0a5a0caa0c8c2a701d1063e0bd805f003a02cc07a818514f603ce2de811f08121d543f082ef01e506160598284807f) (ReplayFast.packedGroup 6 0xb6c42b8269007a075406b8225082e20ba01ec825009e2142018c0330062009c414403186c21eac0198857108e07a416d841f02ae174407885370cd61684146828b16260cec2b380ab011621ca00fc0b30f15002604c809b00261eaa002c107003e002407f810101da044401880ef027a011408d803d09ea04b408c8a7b000900c608d803d04f20bac09e844b02aa070401888310082014c2ab809f04d6049c09f86050bba23a40608a98803f041c07f823d01de001407f8009003e016a004c061012e01040048107000629f2004c0ff00c2025c020823d01de040408180090b7e04d2004c23d01de13d417181cf02ae162c17882bb019209dc53d81190116241c08f85db001217cc0d9856f02d9025e07f8061047a0532030c12100b6048409e8103020204d403082d50b8a010404b808f024a047a091c2d305aa0b6c09a80030031048607f812301de0be4090811f036201042e28135003219dc00141218206040404581208247040c07f81010b6e010408382eb0362047c00c808b00050486059803c823b261457081ac80bf105c31985dd120e01fc1e9838f0502017c3084045808a014a079c9bd01e103b60fb805a81a714445284047808e03cc43540cf819e0caa054c9fd017627aa051c0a30b8a16fc3f640a38f8616dc3e240958b7e1f3a022c045012a0642022c04500b50256022806580ca016c09a4065924203d409a880d02a5011615380ef008a06c40024045812e0114032813d049604ac01e826b024e09e401e80ef0b6e13d40208a9f11ca09142a5832706de052a032c2eb04e6028c0324045823e025c175804504e62994032c3eb015204c404a806512310116081809701de04f413580f502020fdc2f085f10b6e048c020803d01de04f416f809701ea04041fb85db057603242c581990006070c14383f70bc217c402282bb09ae05dc08a81488157137c0d1409782a604d2044c0af00f7199c049404b956a2adc1aa89fe808f03cc04d881c8027107c576843b04ee15c41db81e5002614ea01dc3d3010d005e05984a28027161419e8120801f0b942e0400b8136011c055807a800700f4183800300160094007815d04d604f417482bf03d6012c113400f80b60774001830700160afc00b800f0025005e150858d0b2625f427482268027004c00183070456152c002400f801600940ee8103060e000c0e48017048a06c42a5855310ce047c02a803b051e003c0808045026603b45a6813a802f01042db8013816603ba005c1dd0206134402884d500820b1432e4003860e07740018a37141a2b2c00581410372047433f80410b6e2c2c077400b8206014426a8041058a08da001c00300160104009810101ea077408184d505d216dc0778097162a02bc09e80170111004e005804103ba040c001811505d207242db80ef0dbe0eb4099811f02be004c24888be8017072408a82bf00060774081865d157e047c0998100800702cc0778003000b16dc020400383ba040c2348003000a034c08a81c90016040409981b1023d030e4f489ff018628120aec2710221024e0ae80c50125057652480c114250146028847f023e135c08141538b7e03ba0a6c5b701dd051e0f4807d1365051621b809d02e5005e00b86e680b7005c02d413d802e1eca09ac0170f81047e00b87d48233005c3ee4117802e1da2088c0170f45040e00b877e8203005c3a840ef802e1faa074c0170f9502062ab8080800313b400040dd857a0ae43a140cf8b22164c00940c7870612fc18182ed05f22c1a044c26b149501be0378080810b107c0c4408185ee0cea037c2331619018600b87c10f66098c3d14059959e03ba01fc389007d013600b87c10b8a1fa2024c1d50f25010600b87e8807b005c3c8401d802e1f743de87df00661f8200bc5c7007a005c02485c70166007400b803d0082013200ec333002f007402c803d0b7a1e9c0378017007a16f43d38061004e1dc2037c03d00b216f412387a680c300f42de87a70e86022c092879c802f02cc00b405980c200f601e80590b8e16f43e2405980b2022401e80c7034e021202cc03d018e022453d80590102101c03784770a6e045c2ff86370cf2014c07a8379027a16f43db87cf04ee0402037c08914f60b1401e81f700de017406382a3034e10a42ef80850b4217f429b8116811300f41424085807a05aa02cc03d0639011e1318118807b00f4023844d02ce01362268015020500f605985c7008e0214226804d0322014c1ea842f0492155c11e80cf007a07dc02c80dd0856170c4328089013e0b6c1c6818b05b102162e38af2809b065c023c047023e011c11e80f50382014c2e1875302221ed2023c66f008e170c0e08053048e10bc3b58271013a0f5401e8663009a01e40ca837f05c21e4a023c0b3008e170c12381c100a61dac3c982e1013a0d7c2f58447052e181c41887b50aae0b62023c0b30816170c0e08053028a29ec14b80850e7e1d643b28757011603a43b18537008d021653d81c100a602143a687410e8a0f441c782e1014204d2042c0850ef606ac3b94085828e17540d585e90bba049404241478f0e022c09287ac828b0704029876b0ea6093c3c9411f849a054a08cc2ad1299045e15a811704e2083a024c049018d044620683d5023103a61e8808680b3170c1ea840d089a20fc0888119049e2194074805881bb))) (q (q (ReplayFast.packedGroup 6 0x9416d804500d21fb40a28009009a014a022c76d0b6e1daa021c27900aa09ac02180990136011405440438012025c13c800300a213b4525804f145d00963ca875901561e4a00ec013003a008e001841f00f5007600584170046007407940238eb61e9405587a6803b14e43b582890fd9004e00584170026007401f805300060e8c2ab80f90eb612740f48267013e176c4bb8603026e038a00ec013007e014c00180330016105c16e801d0b821e9200ec01d007e014c050843705ba004c00183a30aae00cc2c782310016105c06a80dd0b820d7c2fb879f0bd217ac03c841b0bba19b430383f70ee2134c20a85370762009409f804300c202f200ec03f00a60b740a28013007e014c001803303561e92009c03f00a6000c1d185570066169c17d800b01f200f4009801d0ed60b741ba4013800609e407c82bf007e014c1d18557057a004c3b2826b0401004e15e809f05ba10dc2ea85f70bd201e433684150a6e08a40f380bf12e5002e00180230ec6002c3ce80130f7602d43a580670fb200cc1d187d704f20d8401f822f0f5a014c02382dd086e17dc03c809280cf002c3ce80970b6e1f5a009c00b0f3a025c064400b80261eb40f480670fae000c005802d0a6e29ec3e880b504ce259c3a5401380ce1f5c0058a7b0fa2000c01987d900461d8c07d874b00be261402985db00b2004a005c7bb011a008c3b187bb00ce1f5c069800306c200fc3d6805300162b14040878c80cf008c3b180030b6e1f641b0803f0f5a014c21b80670e96035c07d87ba81a71eec13780d28047000c07c87bb004602362df87d88047000c17c80230ef2074c064402385f202343ce80230191035e001874b01ae03dc3b140d78e96032400181e305ee1e34005c1d50016034e04b879c819317143eb408d81721d2c0ec8003011a0d843d640bd8e821e4c033878480bf0f4c209807f071e10d406482e5044217041ba83730bd215642ee863301b20e9c02f847d0632173429e400d801a26dc056404b817a27b200cc8110136218a002c04b00320012066c57103fd030613a855113b900a62c38ad1005219ea05dc21f000502e607b8002816b03ec00140b181f2000a055c43902e900e620d8038802309d4008405189a20142011c0230005025e42b8002812b0b6c066408d84d2035a014c485005101de18884f0807f00fc03b8089884201ee1c1800880ef0a9c0e080fc80e71e642e287a480db13cc34640658ac60a4a030c15905820ba4154404f809e018410f8387036d01862c3827704f20182027c04f0af203ec032857100da03e4188406d847216ca032c0fb00b603e4057832d0836006c19f8316809f013c13b82790afe018607d805b812202c420d810c809f03e410f804f0b060424039404f862201b405780fb01960232026c43b03360cc41c1838707d20e945778571167a0d12020c0410172024a020c093017607f2018c0b5018228d405d8a14803f0d1c004401986ae09fa00ac0150a42034a00aca470a1a290a002c04b13f20d4c4fd400380060a5c01840038062000c2ab8249020a00c40898003806204f400a8005024600fc029809f003e03d41768117003210dc07581db0005007e00f804c807f07041854031803e0534020401f800a219c00ac05b020a016c032804c801300543dc80e901f2002400f803f14f600c4190403f807e007c3cd403f801200c43a4898b01d2127420b803e803f007c42b80e8803f1f342db801f04f203a4018874900121f344748079089e226c1d18361038208bc03d401f80621d24004801f00f223a42a987cc807f087c44a401f803e03a201ec27904b1007e20d855104f2061c5688088801303a400f800901f22014074885700790026074803d083e1334074803d0066007c2ed8acf10b62544110800910a900f6074801f0bb62b3c01e806100ee03a42ed8acf007a01842ef863501f200fc13c81cc807f00c43a485370aa200fa01ec03d009e014a03bc0f91009013e0e0804f01d100f62ed8acf00a6070401e87ab0c561f3a01ec2770ae216142c18483007a05a40fc403d8ae20704074801f0bb62b3c42d8951013208b401e401f8bb62b3c074801f00ee014c030c5d50442018203bc0e901f21d82030c7ab06c21f3a01fc0771029007e00f87ab01d200c43a485df0bfa07040788537005a00fc027c0f9103616dc40c403f8bbe17f40188749056e051c13381e90bb6180c04d82dd026e08ea00fc0e9043e09dc2b885850b06120c17381f702d215c42c285830906095c0f9829f003e106c01f401f8062005400f8554807b10ec13b8571079205e416183fd00c100c6074801501f61ee200ac095002a03a401e8030802b02ac00a880105f203a417d85c50492210c2b4856b01ee059404b80530f561d24155804f1081005605582fb01ce171400a884281cb0ac402740ab8b7e02cc3e740618b060d642c2401f803e1d2442b81a100c221d44298815112600cc15b84171136036c17285db0b822b3c05540618e92018407e89850bbe18d42ed8acf082600b429b8679015700cc3e7876100a600244a8401f81f2007c3dc40978f722ce400fc01f0129018642b879a809f027c13480e4808b053c3b14015802a03f201ec0150b8a1f32018c21d06c21eac16b82a7049203dc2ab801f0566014c04f80cc803f1d240a1801f004e0e1401883610f56) (ReplayFast.packedGroup 5 0xc4417380370072004c194805506d2007420185910b26037a02bc029003f006c004401385ce004c2c38585091e0944008801f00361932001c311016a01dc00185b2806304e429280308033067400c405586820022028c297006613fc27c842302a2084418f827b0765013e00d801e809b025c048404b816202ba023c7a90e8e1f0c3de82bd040100de01b80af03e21932000c001016a1d542db87528027120c01085828007004c00140398072000a022c04d0005010e0cd8002807b1574001403b818e000a01ac1e5000500ce0378002805b2c34001402b8472000a014c0630005009621e8002803b114c001401b870e000a008c3430011003e0448002800f0e0c0014001800229ec00584170006001c007801105ca16dc00987a500fa06ec2e085db00a62b3c02b401384ee03e42a881870182032c2c3856f042208e4260401180060d8453d80f90089003e003827700060d840008a7b0016105c3f682bd09a6003c02989dd018214dc0c187a6801f002c0008a7b0006001c1b087ed09a603e43b68277082e035421b809d001e07ec3ca82e1049e17dc05287a6801f015427680e10186012c0278008800f000c0008a7b01f2004c00584170eba1ed42db87b7007e00f40298797049e02cc3c340018026000c00584170002003c3d78797056e020c07c80db014e1d742ed87b5159e00cc3db822112a2014c04c8011000e042c3b9401180061e1c04583cb010a1dca007c00101aa017413b800306c2002c20b80f90022165401685370036014c00e80250fc2003c3cf402587a6017c04387a6803b1d9401d875a8037000c07c804d001100460018361082e011400d80250022014c2db843b0ae21e942c185850376120c2aa85db00b2019200dc7e10b6e1f7a008c0250b6e017a000c00301aa002c15f80f904f2025c00d8361134600440008053008a00743ef805f0fd9000615f81eb05ce025c13c8571019a01c4036825b095a00d4584811b019e0144000401d85ce0afc2db84d3057a07240f584170fc2113c2f286730b3214dc5428227022a22c401581330f05006e04b800301f2004c3d787b50eba113c2ed85b70c761edc1d1803f0aae014c0ad84370351004e001801d14f6106c05880130016010c15f82790aa2161c2c184a9008e19ec00d833f0051011e001841b046215dc0f7852f044e08e41114043808a000c20d8231082e035416e809b008616dc3d385c101e606f402985370aae2b4402d822c80871fb409787a4803b02c400e80130016105c3b287e10b6e1f7c31580970bd227043cf401d800603e400e40258f4e029c3f6401d873a004c06a8003003a025c03f80430236)) (q (ReplayFast.packedGroup 4 0x78432c85790029001614b803f017602e4057800300020064002800b0eea135c0298a45149e078400483d3005a01443de40058002005a001c0230b8a009417d80a3126e00fc3da805305aa09a404f80030ea602e43b585d50bd62b3c3038617000a01243c982fd04fa04a2002c2fb0166028a001c02505f6028c49b87b5007e014c04f826905aa000c3ef88c50176002c06a82b1082e023c07e87810492155c0de80730aa20b1c00280db00f20ecc04a879300660c7c004400585aa176c2ee86030c3208fc17e81e7016e0122001c02505f6000c2e280a3126e00fc3da80e500a5000e00785c50ea5000605a800104f20024015809100360c1c13b800d006100060018a7b017609640004003804a00142c380090086000c084804e8007009400285850012010c0018007008202c400e804b167a0f0c18a40058012000c002800d816201140254005808200940048043000a00ec00040038012009400180b1003600f40224003817602c4001829700820004002c0b514f60132001c31105ce02ec00280370006004c19280570c860042002c0250176006c015800d006a00a400985d70009003601280bb005e02b403581fb0006006c015803509da001605a800d0622004c194800b061e03140024003804a00bc056806b03e201d406880bb0006) (q (ReplayFast.packedGroup 2 0x1ef4004811d0f3100260008003000e1ef43a387c3007e014c14b87a900121d7c21b81748013001c0018001052e00fc02982f904920c0c010854f0b0e09840234007804a007c01e40058002000c3ba80050e8e000c05d800b011602cc3c44005807e0a5c0008003017602e400c80af000a13b4087820b08ee) (ReplayFast.packedGroup 1 0x400185a70046028a001c00300021f14002800f000d00160138004800f000400187470176002c3e184d3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17527 : (runProg 6 (evenMask 217) (s17527,get4 s17527 0) p17527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17527 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z5225 u36 36),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1324,(R Z6994 u108 108),Z1324,Z1324⟩,(R u109 Z2326 109),Z3570⟩,⟨⟨(R u12 Z475 12),Z5732,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1472 29),Z7542,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2549 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6268 u108 108),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u80 Z1640 80),(R u103 Z2832 103),Z4414⟩,⟨⟨Z1132,Z6520,Z1132,Z1132⟩,(R u56 Z2044 56),(R (R u124 Z3100 124) u128 128),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5298,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1348,Z7216,Z1348,Z1348⟩,(R u109 Z2359 109),Z3633⟩,⟨⟨Z531,Z5838,Z531,Z531⟩,⟨(R u93 Z1495 93),(R Z7612 u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2589 49),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z932 u84 84),Z6382,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1755,(R u64 (R u56 Z2858 56) 64),Z4548⟩,⟨⟨Z1158,Z6580,Z1158,Z1158⟩,Z2151,(R Z3207 u128 128),(R (R Z4832 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5544 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1384,(R Z7336 u108 108),Z1384,Z1384⟩,(R u109 (R u103 Z2419 103) 109),Z3724⟩,⟨⟨(R u12 (R u4 Z580 4) 12),Z6118,(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨(R u93 Z1528 93),(R Z7741 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2677 u84 84) u120 120),Z4202⟩,⟨⟨(R u20 (R u4 Z997 4) 20),Z6432,(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,(R (R Z1866 u68 68) u108 108),(R u124 Z2973 124),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1193,(R Z6630 u108 108),Z1193,Z1193⟩,Z2212,(R u64 Z3274 64),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u103 Z341 103),Z5654,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1413,Z7504,Z1413,Z1413⟩,(R u113 Z2508 113),Z3854⟩,⟨⟨(R u80 Z712 80),Z6204,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u29 Z1567 29),Z2778,Z4318⟩,⟨⟨Z1091,Z6474,Z1091,Z1091⟩,Z1971,(R u124 Z3026 124),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u120 120),Z6682,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u45 Z2304 45),Z3455,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5248 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1330,Z7042,Z1330,Z1330⟩,(R u45 Z2331 45),Z3577⟩,⟨⟨Z504,Z5741,Z504,Z504⟩,⟨(R u29 Z1483 29),(R Z7547 u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2553 113),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6276,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1654 u128 128),(R u64 (R u56 Z2842 56) 64),Z4434⟩,⟨⟨Z1137,Z6536,Z1137,Z1137⟩,Z2067,(R u45 (R u29 Z3115 29) 45),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5454 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,(R Z7231 u108 108),Z1356,Z1356⟩,(R u109 Z2363 109),Z3644⟩,⟨⟨Z557,Z6038,Z557,Z557⟩,⟨(R u93 Z1499 93),(R Z7636 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2603 113),Z4122⟩,⟨⟨Z980,Z6404,Z980,Z980⟩,Z1763,(R u113 Z2921 113),Z4620⟩,⟨⟨Z1169,Z6592,Z1169,Z1169⟩,Z2159,(R u64 Z3216 64),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,Z5599,Z290,Z290⟩,⟨Z1391,(R Z7346 u108 108),Z1391,Z1391⟩,(R u109 (R u103 Z2423 103) 109),Z3758⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6154,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),(R Z7825 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2713 113),Z4210⟩,⟨⟨(R u20 Z1002 20),Z6450,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u109 (R u103 Z1899 103) 109),(R u124 Z2984 124),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1201,(R Z6638 u108 108),Z1201,Z1201⟩,(R Z2238 u108 108),Z3317,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R Z5670 u36 36),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1419 12),Z7514,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2512 113),Z3866⟩,⟨⟨(R Z745 u16 16),Z6214,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u93 Z1581 93),(R Z2782 u120 120),Z4342⟩,⟨⟨Z1107,Z6484,Z1107,Z1107⟩,(R u103 Z2007 103),(R u124 Z3031 124),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6912,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2314 109),Z3462,(R (R Z4896 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5262,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1335,Z7176,Z1335,Z1335⟩,(R u45 Z2335 45),Z3593⟩,⟨⟨(R Z508 u76 76),Z5752,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1487 93),Z7570,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2557 113),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6354,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u113 (R u65 Z1701 65) 113),(R u64 (R u56 Z2849 56) 64),Z4466⟩,⟨⟨Z1142,Z6548,Z1142,Z1142⟩,(R u109 Z2110 109),(R u109 (R u93 Z3150 93) 109),(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5468 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,Z7244,Z1360,Z1360⟩,(R u45 Z2385 45),Z3675⟩,⟨⟨(R Z562 u76 76),Z6062,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z7680,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2613 113),Z4142⟩,⟨⟨(R Z986 u84 84),Z6416,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u103 Z1796 103),(R u113 Z2934 113),Z4672⟩,⟨⟨Z1175,Z6608,Z1175,Z1175⟩,(R Z2185 u108 108),(R Z3260 u128 128),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5608 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1402,Z7384,Z1402,Z1402⟩,(R Z2457 u16 16),Z3765⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6182,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1536 93),Z2734,Z4230⟩,⟨⟨(R u20 (R u4 Z1008 4) 20),Z6458,(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,Z1931,(R u124 Z2988 124),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u20 Z1206 20),Z6658,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2243,Z3337,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5697,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z7518,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u113 Z2521 113),Z3878⟩,⟨⟨(R u80 Z758 80),Z6242,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u93 Z1591 93),(R Z2786 u120 120),Z4370⟩,⟨⟨Z1117,Z6504,Z1117,Z1117⟩,(R u103 Z2019 103),(R u124 Z3035 124),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u93 Z1292 93),Z6947,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2318 109),Z3531,(R Z5117 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5275 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z7204,Z1343,Z1343⟩,(R u45 Z2339 45),Z3615⟩,⟨⟨Z512,(R Z5772 u36 36),Z512,Z512⟩,⟨(R u93 Z1491 93),(R Z7581 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2576 49),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z926,Z6370,Z926,Z926⟩,(R (R Z1735 u2 2) u36 36),(R u56 Z2853 56),Z4506⟩,⟨⟨Z1148,Z6556,Z1148,Z1148⟩,(R u109 Z2122 109),Z3183,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,Z7309,Z1380,Z1380⟩,(R u45 Z2398 45),Z3715⟩,⟨⟨(R u12 (R u4 Z573 4) 12),Z6080,(R u12 (R u4 Z573 4) 12),(R u12 (R u4 Z573 4) 12)⟩,⟨(R u29 Z1507 29),(R Z7713 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2617 113),Z4186⟩,⟨⟨(R u20 Z993 20),(R Z6424 u108 108),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1845,Z2965,Z4706⟩,⟨⟨Z1181,Z6616,Z1181,Z1181⟩,Z2189,(R u64 Z3267 64),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z299 u72 72),(R Z5615 u36 36),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1409,Z7493,Z1409,Z1409⟩,(R u49 Z2492 49),Z3830⟩,⟨⟨(R Z693 u16 16),Z6190,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u29 Z1556 29),Z2768,Z4248⟩,⟨⟨(R u93 Z1070 93),(R Z6466 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1943,Z3011,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u56 Z1216 56),Z6668,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u45 Z2298 45),Z3434,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨Z459,Z5718,Z459,Z459⟩,⟨(R u124 Z1452 124),Z7531,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2527 49),Z3882⟩,⟨⟨(R u80 Z813 80),Z6254,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u93 Z1595 93),Z2828,Z4386⟩,⟨⟨Z1121,Z6512,Z1121,Z1121⟩,(R u103 Z2027 103),(R u124 Z3080 124),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1316,Z6982,Z1316,Z1316⟩,(R u109 Z2322 109),Z3563,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5236,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,(R Z7009 u108 108),Z1327,Z1327⟩,(R u109 Z2328 109),Z3572⟩,⟨⟨Z478,Z5733,Z478,Z478⟩,⟨(R u29 Z1473 29),Z7543,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2550 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6270,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,(R u80 Z1644 80),(R u103 Z2833 103),Z4418⟩,⟨⟨Z1133,Z6524,Z1133,Z1133⟩,(R u103 Z2057 103),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5302,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1353,Z7219,Z1353,Z1353⟩,(R u109 Z2360 109),Z3637⟩,⟨⟨Z550,Z5842,Z550,Z550⟩,⟨(R u93 Z1496 93),Z7618,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2590 49),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z933 u84 84),Z6386,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1756,(R u56 Z2859 56),Z4550⟩,⟨⟨Z1160,Z6582,Z1160,Z1160⟩,Z2152,(R Z3208 u128 128),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z5549 u36 36),Z247,Z247⟩,⟨Z1385,Z7337,Z1385,Z1385⟩,(R u109 Z2420 109),Z3733⟩,⟨⟨(R u12 Z581 12),Z6122,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1529 93),(R Z7749 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2681,Z4204⟩,⟨⟨(R u20 Z998 20),Z6434,(R u20 Z998 20),(R u20 Z998 20)⟩,(R (R Z1868 u68 68) u108 108),(R u124 Z2975 124),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1195,(R Z6632 u108 108),Z1195,Z1195⟩,Z2235,(R u64 (R u56 Z3278 56) 64),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u103 Z342 103),Z5657,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1414,(R Z7505 u108 108),Z1414,Z1414⟩,(R u113 Z2509 113),Z3855⟩,⟨⟨Z714,(R Z6206 u108 108),Z714,Z714⟩,(R u29 Z1568 29),Z2779,Z4322⟩,⟨⟨Z1095,Z6476,Z1095,Z1095⟩,Z1972,(R u124 Z3028 124),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6684,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R u45 Z2306 45),Z3456,(R (R Z4889 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5249,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1331,Z7087,Z1331,Z1331⟩,(R u45 Z2332 45),Z3578⟩,⟨⟨Z505,Z5742,Z505,Z505⟩,⟨(R u93 Z1484 93),(R Z7549 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2554 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6278,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u49 (R u1 Z1669 1) 49),(R u56 Z2843 56),Z4442⟩,⟨⟨Z1138,Z6538,Z1138,Z1138⟩,(R (R Z2082 u72 72) u120 120),(R u45 (R u29 Z3121 29) 45),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5455,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1357,(R Z7241 u108 108),Z1357,Z1357⟩,(R u109 Z2364 109),Z3645⟩,⟨⟨(R Z559 u76 76),Z6046,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,Z7637,Z1500,Z1500⟩,(R u113 Z2604 113),Z4130⟩,⟨⟨(R Z983 u84 84),Z6406,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1765,(R u113 Z2927 113),Z4652⟩,⟨⟨Z1170,Z6596,Z1170,Z1170⟩,Z2182,Z3237,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z291,Z5602,Z291,Z291⟩,⟨Z1392,Z7348,Z1392,Z1392⟩,(R u109 Z2424 109),Z3759⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6156,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z7835,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2714 113),Z4218⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),Z6452,(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,(R u109 Z1905 109),(R u124 Z2985 124),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u20 Z1202 20),(R Z6648 u108 108),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R Z2239 u108 108),Z3318,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5674,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z7515 u108 108),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u113 Z2514 113),Z3868⟩,⟨⟨(R Z747 u16 16),Z6216,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u93 Z1582 93),(R Z2783 u120 120),Z4350⟩,⟨⟨Z1108,Z6486,Z1108,Z1108⟩,(R u103 Z2009 103),(R u124 Z3032 124),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6921,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2315 109),Z3463,(R (R Z4897 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1336,Z7177,Z1336,Z1336⟩,(R u45 Z2336 45),Z3594⟩,⟨⟨(R Z509 u76 76),(R Z5754 u36 36),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),(R Z7571 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2558 113),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6356,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u113 (R u65 Z1704 65) 113),(R u56 Z2850 56),Z4478⟩,⟨⟨Z1143,Z6550,Z1143,Z1143⟩,(R u109 Z2115 109),(R u109 (R u93 Z3151 93) 109),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5474,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1368,Z7246,Z1368,Z1368⟩,(R u45 Z2386 45),Z3708⟩,⟨⟨(R Z563 u76 76),Z6068,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),Z7689,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2614 113),Z4146⟩,⟨⟨Z988,Z6418,Z988,Z988⟩,(R u103 Z1797 103),(R u113 Z2939 113),Z4692⟩,⟨⟨Z1178,Z6610,Z1178,Z1178⟩,(R Z2186 u108 108),(R Z3261 u128 128),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5610 u36 36),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,Z7390,Z1406,Z1406⟩,(R u80 Z2476 80),Z3767⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6184,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1553,(R u56 Z2748 56),Z4232⟩,⟨⟨(R u20 (R u4 Z1009 4) 20),Z6460,(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,Z1936,Z2991,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u56 (R u20 Z1208 20) 56),Z6660,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,(R u12 Z2246 12),Z3339,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5708 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z7519,Z1440,Z1440⟩,Z2522,Z3879⟩,⟨⟨Z776,Z6246,Z776,Z776⟩,(R u93 Z1592 93),Z2787,Z4374⟩,⟨⟨Z1118,(R Z6506 u108 108),Z1118,Z1118⟩,(R u103 Z2024 103),Z3041,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u93 Z1293 93),Z6954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2319 109),Z3536,(R Z5138 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5276 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1344,Z7207,Z1344,Z1344⟩,(R u109 Z2356 109),Z3616⟩,⟨⟨(R u12 Z518 12),(R Z5773 u36 36),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1492 93),Z7582,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2578 49),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z927,Z6372,Z927,Z927⟩,(R (R Z1736 u2 2) u36 36),(R u64 (R u56 Z2854 56) 64),Z4510⟩,⟨⟨Z1149,Z6562,Z1149,Z1149⟩,Z2133,Z3201,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5520,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1381,Z7312,Z1381,Z1381⟩,(R u109 Z2409 109),Z3716⟩,⟨⟨(R u12 (R u4 Z574 4) 12),Z6082,(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,⟨(R u29 Z1508 29),(R Z7715 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2628,Z4194⟩,⟨⟨(R u20 Z994 20),Z6426,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1847,(R Z2967 u60 60),Z4730⟩,⟨⟨Z1183,Z6620,Z1183,Z1183⟩,Z2197,(R u64 Z3268 64),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R Z5616 u36 36),Z300,Z300⟩,⟨Z1410,(R Z7494 u108 108),Z1410,Z1410⟩,(R u49 Z2505 49),Z3843⟩,⟨⟨(R Z694 u16 16),Z6191,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u29 Z1564 29),Z2769,Z4250⟩,⟨⟨(R u93 Z1076 93),(R Z6468 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1948,Z3018,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u56 (R u20 Z1219 20) 56),Z6676,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,(R u45 Z2300 45),Z3451,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨Z465,Z5719,Z465,Z465⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z7539 u108 108),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u49 Z2528 49),Z3885⟩,⟨⟨(R u80 Z819 80),Z6258,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1606,(R u103 Z2829 103),Z4394⟩,⟨⟨Z1122,Z6514,Z1122,Z1122⟩,(R u103 Z2028 103),(R u124 Z3082 124),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1321,Z6984,Z1321,Z1321⟩,(R u109 Z2323 109),Z3564,(R Z5150 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5237 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1328,(R Z7017 u108 108),Z1328,Z1328⟩,Z2329,Z3574⟩,⟨⟨Z491,Z5737,Z491,Z491⟩,⟨(R u29 Z1474 29),Z7544,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2551 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6272,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R u80 Z1646 80),(R Z2835 u120 120),Z4422⟩,⟨⟨Z1134,Z6526,Z1134,Z1134⟩,(R u103 Z2058 103),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5433 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1354,Z7227,Z1354,Z1354⟩,(R u109 Z2361 109),Z3639⟩,⟨⟨Z551,Z5868,Z551,Z551⟩,⟨(R u93 Z1497 93),Z7625,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2591 49),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z936,Z6392,Z936,Z936⟩,Z1761,(R u64 (R u56 Z2860 56) 64),Z4594⟩,⟨⟨Z1161,Z6584,Z1161,Z1161⟩,Z2156,Z3209,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨Z267,Z5557,Z267,Z267⟩,⟨Z1388,Z7338,Z1388,Z1388⟩,(R u109 Z2421 109),Z3735⟩,⟨⟨(R u12 (R u4 Z585 4) 12),Z6146,(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,⟨(R u93 Z1530 93),Z7789,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2682 49),Z4206⟩,⟨⟨(R u20 (R u4 Z999 4) 20),Z6442,(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,(R (R Z1869 u68 68) u108 108),(R u124 Z2976 124),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1196,(R Z6634 u108 108),Z1196,Z1196⟩,(R Z2236 u108 108),(R u64 (R u56 Z3279 56) 64),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u103 Z344 103),Z5661,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u20 Z1415 20),Z7506,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2510 113),Z3856⟩,⟨⟨Z722,Z6210,Z722,Z722⟩,(R u29 Z1569 29),Z2780,Z4334⟩,⟨⟨Z1096,Z6478,Z1096,Z1096⟩,Z1974,(R u124 Z3029 124),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6903,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u45 Z2312 45),Z3458,(R (R Z4892 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5253,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1332,Z7165,Z1332,Z1332⟩,(R u45 Z2333 45),Z3589⟩,⟨⟨(R Z506 u76 76),Z5745,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),Z7559,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2555 113),(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6286,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u49 (R u1 Z1675 1) 49),(R u64 (R u56 Z2845 56) 64),Z4450⟩,⟨⟨Z1139,Z6540,Z1139,Z1139⟩,Z2083,(R u109 (R u93 Z3141 93) 109),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5458,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1358,Z7242,Z1358,Z1358⟩,(R u109 Z2365 109),Z3649⟩,⟨⟨(R Z560 u76 76),Z6050,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R Z7660 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2605 113),Z4134⟩,⟨⟨(R Z984 u84 84),Z6408,(R Z984 u84 84),(R Z984 u84 84)⟩,(R (R (R Z1788 u3 3) u36 36) u39 39),(R u113 Z2928 113),Z4668⟩,⟨⟨Z1171,(R Z6602 u108 108),Z1171,Z1171⟩,(R Z2183 u108 108),(R Z3258 u128 128),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,Z5606,Z293,Z293⟩,⟨Z1394,(R Z7370 u108 108),Z1394,Z1394⟩,Z2435,Z3763⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6170,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z7844,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2720 113),Z4226⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),Z6454,(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,(R u109 (R u103 Z1911 103) 109),(R u124 Z2986 124),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1203,Z6654,Z1203,Z1203⟩,(R Z2240 u108 108),Z3326,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5678,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1424 20),Z7516,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2515 113),Z3874⟩,⟨⟨(R u80 Z755 80),Z6224,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u93 Z1583 93),(R Z2784 u120 120),Z4362⟩,⟨⟨Z1111,Z6488,Z1111,Z1111⟩,(R u103 Z2010 103),(R u124 Z3033 124),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6927,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2316 109),Z3464,(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5270 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1337,Z7180,Z1337,Z1337⟩,(R u45 Z2337 45),Z3595⟩,⟨⟨Z510,(R Z5759 u36 36),Z510,Z510⟩,⟨(R u93 Z1489 93),Z7572,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2574,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z883,Z6358,Z883,Z883⟩,(R u113 (R u65 Z1705 65) 113),(R u64 (R u56 Z2851 56) 64),Z4486⟩,⟨⟨Z1145,Z6552,Z1145,Z1145⟩,(R u109 Z2116 109),Z3158,(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5510,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z7265 u108 108),Z1370,Z1370⟩,(R u45 Z2394 45),Z3710⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z6070,(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R u29 Z1505 29),Z7692,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2615 113),Z4162⟩,⟨⟨(R u20 Z990 20),Z6420,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u103 Z1808 103),Z2942,Z4702⟩,⟨⟨Z1179,Z6612,Z1179,Z1179⟩,Z2187,Z3263,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5611 u36 36),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1407,Z7489,Z1407,Z1407⟩,(R (R Z2482 u108 108) u128 128),Z3773⟩,⟨⟨Z671,Z6186,Z671,Z671⟩,(R u29 Z1554 29),(R u56 Z2749 56),Z4234⟩,⟨⟨Z1042,Z6462,Z1042,Z1042⟩,Z1937,Z2997,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u56 Z1210 56),Z6664,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u12 Z2249 12),Z3373,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5710 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1443 124),Z7520,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2524 49),Z3880⟩,⟨⟨(R u80 Z806 80),Z6250,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u93 Z1593 93),(R u56 Z2796 56),Z4376⟩,⟨⟨Z1119,(R Z6508 u108 108),Z1119,Z1119⟩,(R u103 Z2025 103),Z3044,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1304,Z6959,Z1304,Z1304⟩,(R u109 Z2320 109),Z3538,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5279,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1345,Z7210,Z1345,Z1345⟩,(R u109 Z2357 109),Z3620⟩,⟨⟨(R u12 Z519 12),(R Z5777 u36 36),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1493 93),Z7583,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2586 49),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R Z930 u84 84),(R Z6374 u108 108),(R Z930 u84 84),(R Z930 u84 84)⟩,Z1750,(R u64 (R u56 Z2855 56) 64),Z4526⟩,⟨⟨Z1154,Z6572,Z1154,Z1154⟩,Z2136,(R Z3205 u128 128),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1382,Z7321,Z1382,Z1382⟩,(R u109 (R u103 Z2410 103) 109),Z3719⟩,⟨⟨(R u12 Z575 12),Z6086,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1510 29),Z7718,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u124 Z2662 124),Z4198⟩,⟨⟨(R u20 (R u4 Z995 4) 20),Z6428,(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,Z1850,(R Z2968 u60 60),Z4732⟩,⟨⟨Z1184,Z6622,Z1184,Z1184⟩,Z2199,(R u64 (R u56 Z3272 56) 64),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u8 8) u39 39),Z5618,(R (R (R Z323 u3 3) u8 8) u39 39),(R (R (R Z323 u3 3) u8 8) u39 39)⟩,⟨Z1411,Z7495,Z1411,Z1411⟩,(R u113 Z2506 113),Z3848⟩,⟨⟨(R Z695 u16 16),Z6192,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u29 Z1565 29),Z2770,Z4314⟩,⟨⟨(R u93 Z1077 93),Z6470,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1962,(R Z3020 u60 60),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1229,Z6678,Z1229,Z1229⟩,(R u45 Z2302 45),Z3452,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z471 12),Z5723,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1469 29),Z7540,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2530 49),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6262,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R Z1627 u16 16),(R u103 Z2830 103),Z4400⟩,⟨⟨Z1125,Z6516,Z1125,Z1125⟩,(R u103 Z2029 103),(R u124 Z3087 124),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z1322,(R Z6985 u108 108),Z1322,Z1322⟩,(R u109 Z2324 109),Z3566,(R Z5155 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1329,Z7029,Z1329,Z1329⟩,(R u45 Z2330 45),Z3575⟩,⟨⟨Z502,Z5738,Z502,Z502⟩,⟨(R u29 Z1477 29),(R Z7546 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2552 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6274,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R u80 Z1649 80),(R u56 Z2841 56),Z4426⟩,⟨⟨Z1136,Z6528,Z1136,Z1136⟩,(R u103 Z2061 103),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z7230,Z1355,Z1355⟩,(R u109 Z2362 109),Z3642⟩,⟨⟨Z555,Z6035,Z555,Z555⟩,⟨(R u93 Z1498 93),Z7635,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2602 113),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u20 Z941 20),Z6402,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1762,(R u49 Z2895 49),Z4618⟩,⟨⟨Z1167,Z6588,Z1167,Z1167⟩,Z2158,Z3211,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z5598 u36 36),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1389,Z7339,Z1389,Z1389⟩,(R u109 (R u103 Z2422 103) 109),Z3756⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6150,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z7798 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2708 113),Z4208⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),Z6444,(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,(R (R Z1870 u68 68) u108 108),(R u124 Z2983 124),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1198,(R Z6636 u108 108),Z1198,Z1198⟩,(R Z2237 u108 108),(R u64 (R u56 Z3284 56) 64),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u103 Z345 103),(R Z5666 u36 36),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1416 12),Z7512,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2511 113),Z3861⟩,⟨⟨Z724,Z6212,Z724,Z724⟩,(R u93 Z1580 93),(R Z2781 u120 120),Z4336⟩,⟨⟨Z1101,Z6482,Z1101,Z1101⟩,Z1975,(R u124 Z3030 124),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z1254,Z6905,Z1254,Z1254⟩,(R u109 Z2313 109),Z3460,(R (R Z4893 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5261,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1333,Z7175,Z1333,Z1333⟩,(R u45 Z2334 45),Z3591⟩,⟨⟨(R Z507 u76 76),Z5746,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),Z7567,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2556 113),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u113 (R u65 Z1695 65) 113),(R u56 Z2847 56),Z4462⟩,⟨⟨Z1140,(R Z6542 u108 108),Z1140,Z1140⟩,(R u45 Z2084 45),(R u109 (R u93 Z3147 93) 109),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5464 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1359,Z7243,Z1359,Z1359⟩,(R u45 Z2383 45),Z3672⟩,⟨⟨(R Z561 u76 76),Z6054,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),(R Z7667 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2612 113),Z4138⟩,⟨⟨(R Z985 u84 84),Z6412,(R Z985 u84 84),(R Z985 u84 84)⟩,(R (R Z1789 u3 3) u36 36),(R u113 Z2933 113),Z4670⟩,⟨⟨Z1173,(R Z6604 u108 108),Z1173,Z1173⟩,(R Z2184 u108 108),(R Z3259 u128 128),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5607,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,(R Z7378 u108 108),Z1395,Z1395⟩,(R u64 Z2452 64),Z3764⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6180,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1535 93),Z2731,Z4228⟩,⟨⟨(R u20 (R u4 Z1006 4) 20),Z6456,(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,Z1924,(R u124 Z2987 124),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u56 Z1205 56),Z6656,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2241,Z3333,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5693,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1425 12),Z7517,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2519 113),Z3875⟩,⟨⟨(R u80 Z756 80),Z6238,(R u80 Z756 80),(R u80 Z756 80)⟩,(R u93 Z1590 93),Z2785,Z4366⟩,⟨⟨Z1114,Z6500,Z1114,Z1114⟩,(R u103 Z2013 103),(R u124 Z3034 124),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),Z6946,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2317 109),Z3528,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5271 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,(R Z7181 u108 108),Z1342,Z1342⟩,(R u45 Z2338 45),Z3614⟩,⟨⟨(R Z511 u76 76),(R Z5769 u36 36),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1490 93),Z7580,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2575,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u20 Z894 20),Z6360,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1712,(R u56 Z2852 56),Z4494⟩,⟨⟨Z1146,Z6554,Z1146,Z1146⟩,(R u109 Z2121 109),(R u64 Z3169 64),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1374,Z7285,Z1374,Z1374⟩,(R u45 Z2395 45),Z3713⟩,⟨⟨(R u12 Z569 12),Z6078,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),Z7707,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2616 113),Z4182⟩,⟨⟨(R u20 (R u4 Z992 4) 20),(R Z6422 u108 108),(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,Z1815,Z2946,Z4704⟩,⟨⟨Z1180,Z6614,Z1180,Z1180⟩,(R Z2188 u108 108),(R u64 (R u56 Z3266 56) 64),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨Z298,(R Z5612 u36 36),Z298,Z298⟩,⟨Z1408,Z7490,Z1408,Z1408⟩,(R u49 Z2490 49),Z3823⟩,⟨⟨(R Z692 u16 16),Z6188,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u29 Z1555 29),(R u56 Z2750 56),Z4246⟩,⟨⟨(R u29 Z1044 29),Z6464,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1940,Z2999,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u56 (R u20 Z1214 20) 56),Z6666,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,(R u12 Z2255 12),Z3385,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5715 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1446 124),Z7523,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2525 49),Z3881⟩,⟨⟨(R u80 Z807 80),Z6252,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u93 Z1594 93),(R u103 Z2827 103),Z4378⟩,⟨⟨Z1120,Z6510,Z1120,Z1120⟩,(R u103 Z2026 103),Z3051,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z1307,Z6960,Z1307,Z1307⟩,(R u109 Z2321 109),Z3540,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5283,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,Z7215,Z1347,Z1347⟩,(R u109 Z2358 109),Z3632⟩,⟨⟨(R u12 Z522 12),(R Z5788 u36 36),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1494 93),Z7584,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2587 49),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z931 u84 84),Z6378,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1752,(R u56 Z2856 56),Z4546⟩,⟨⟨Z1155,Z6578,Z1155,Z1155⟩,Z2150,(R Z3206 u128 128),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5540,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,Z7332,Z1383,Z1383⟩,(R u109 Z2411 109),Z3722⟩,⟨⟨(R u12 (R u4 Z579 4) 12),Z6106,(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u93 Z1527 93),Z7725,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u124 Z2668 124),Z4200⟩,⟨⟨(R u20 Z996 20),Z6430,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1856,(R Z2970 u60 60),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1190,Z6624,Z1190,Z1190⟩,Z2209,(R u64 (R u56 Z3273 56) 64),(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z325 u3 3) u8 8) u39 39),Z5623,(R (R (R Z325 u3 3) u8 8) u39 39),(R (R (R Z325 u3 3) u8 8) u39 39)⟩,⟨Z1412,Z7501,Z1412,Z1412⟩,(R u113 Z2507 113),Z3852⟩,⟨⟨Z696,Z6200,Z696,Z696⟩,(R u29 Z1566 29),Z2777,Z4316⟩,⟨⟨(R u93 Z1083 93),Z6472,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1963,(R Z3023 u60 60),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6680,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,(R u45 Z2303 45),Z3454,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z472 12),Z5724,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1470 29),Z7541,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2531 49),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z6266 u108 108),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R u80 Z1638 80),Z2831,Z4402⟩,⟨⟨Z1128,Z6518,Z1128,Z1128⟩,Z2030,(R u124 Z3093 124),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z1323,Z6987,Z1323,Z1323⟩,(R u109 Z2325 109),Z3569,Z5163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17527 ok17527)
