import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s12589 : Store4 := (node (node (node (node (node (lf 548869) (lf 135804116066455) (lf 3318163) (lf 819750793988456494)) (node (lf 1543675913) (lf 1990851) (lf 139648916504620) (lf 8322285620)) (node (lf 7852171301) (lf 140203773485231) (lf 109956397858883) (lf 1144046255204073536)) (node (lf 110514274869385) (lf 14093884496544902529118) (lf 1080956277868068904) (lf 129753378816036))) (node (node (lf 11074084997) (lf 136903762043093) (lf 3195245) (lf 963865983540903982)) (node (lf 125355399856260) (lf 7047274535) (lf 112155286855732) (lf 100063880151094)) (node (lf 532521) (lf 135256306770130) (lf 1080980471888609364) (lf 1117004866096398412)) (node (lf 13758980235) (lf 3408145) (lf 116553870114860) (lf 108864805060676))) (node (node (lf 109962438189188) (lf 6510321741) (lf 3187075) (lf 112155286831156)) (node (lf 11068262641749675245580) (lf 7449976939) (lf 100066497396790) (lf 1144024264971190336)) (node (lf 680003) (lf 69827109511255) (lf 139646433230915) (lf 1117024657305698416)) (node (lf 12322848423038629232654) (lf 3522863) (lf 5235015724) (lf 12322848423038629232654))) (node (node (lf 149536802717708) (lf 1585320401457348696) (lf 954855485616971816) (lf 1144026463994478644)) (node (lf 7583703087) (lf 131957302001868) (lf 117653516083264) (lf 116554675683392)) (node (lf 98531217785703672605851654) (lf 140204310323383) (lf 1080956277062271016) (lf 129751499767816)) (node (lf 51132995510293) (lf 3457357) (lf 139646433083436) (lf 51132995510293)))) (node (node (node (lf 1106053) (lf 9076798001593970114710) (lf 3473761) (lf 900815587818078254)) (node (lf 221203) (lf 7852597349) (lf 95668451000366) (lf 1144046255204073524)) (node (lf 16510279846) (lf 1144046262788341934) (lf 112155421147203) (lf 963880277192065096)) (node (lf 114912455598217) (lf 17114775774) (lf 95662746484780) (lf 936857585284857894))) (node (node (lf 9597689991) (lf 136354006221012) (lf 3375473) (lf 9371909855430677545006)) (node (lf 127005875314855) (lf 16577847527) (lf 10939531316) (lf 100063880265782)) (node (lf 516123) (lf 68727597867093) (lf 1144030862041055299) (lf 116556554731598)) (node (lf 12249124504285601153092) (lf 3424537) (lf 136347495333932) (lf 13960265798))) (node (node (lf 9887797121270128132100) (lf 1826911) (lf 3441021) (lf 6442975284)) (node (lf 91277957943850287122169870) (lf 68726792478765) (lf 1144021519950659638) (lf 1080976068271767616)) (node (lf 1728707) (lf 69826975162455) (lf 139648916504700) (lf 11811553307)) (node (lf 132505178579145) (lf 3375425) (lf 131948912050220) (lf 132505178579145))) (node (node (lf 14161207443) (lf 827459) (lf 4496719916) (lf 136347495546932)) (node (lf 7583703085) (lf 69826438324303) (lf 131952334995520) (lf 1144030862041055296)) (node (lf 8486466154191170060422) (lf 8121147509) (lf 900812289283194920) (lf 8781442890692871716878)) (node (lf 134704738771141) (lf 3457359) (lf 131949717749804) (lf 134704738771141)))) (node (node (node (lf 1335431) (lf 66526963769431) (lf 3162467) (lf 963865983540789294)) (node (lf 303139) (lf 7315693637) (lf 95668451377198) (lf 900819985864589366)) (node (lf 450613) (lf 62129856946225) (lf 131952334995534) (lf 112158508171340)) (node (lf 128107132035209) (lf 3293443) (lf 1116988373152940076) (lf 108863462883376))) (node (node (lf 13355901063) (lf 761931) (lf 3506545) (lf 918834384642424884)) (node (lf 792726454291169416) (lf 108807751488355205487820872) (lf 136347495456820) (lf 918844280247222336)) (node (lf 8523358271) (lf 68727329169461) (lf 1117010363385823299) (lf 139646433230926)) (node (lf 130306155323595) (lf 3309863) (lf 100060793061420) (lf 15570960488))) (node (node (lf 5301723143) (lf 6376054863) (lf 3359103) (lf 139646432968756)) (node (lf 96768768655502) (lf 68726792429645) (lf 112155286831139) (lf 116553870327872)) (node (lf 117111747322053) (lf 140204444672243) (lf 92363272060968) (lf 972886377069330459)) (node (lf 1728595) (lf 3522881) (lf 112155421147180) (lf 1728595))) (node (node (lf 5704687637) (lf 106994141370981130044981282) (lf 4496818220) (lf 116556554731572)) (node (lf 91882494649641645491191848) (lf 69826438291503) (lf 136347495456832) (lf 117656066375744)) (node (lf 40136939708425) (lf 136905708339416) (lf 963862685005905960) (lf 130851414065166)) (node (lf 134154714497220) (lf 3391829) (lf 139646433460268) (lf 134154714497220)))) (node (node (node (lf 1335443) (lf 66526963769417) (lf 3342691) (lf 95665833639982)) (node (lf 29140078370853) (lf 15369543845) (lf 10939269172) (lf 963870381587300406)) (node (lf 532533) (lf 132507191877809) (lf 139648916504654) (lf 963882478765523020)) (node (lf 8560262142083443753096) (lf 3482023) (lf 4295393324) (lf 127555160834096))) (node (node (lf 598025) (lf 104576584825608356753915930) (lf 3211639) (lf 1116992771199516724)) (node (lf 3154485291) (lf 136905372803273) (lf 139648916504628) (lf 109957605818432)) (node (lf 175926223028272) (lf 136355885498596) (lf 136347495694403) (lf 136347764326478)) (node (lf 129756131049668) (lf 3522861) (lf 100063880069164) (lf 134154915053656))) (node (node (lf 95667109314694) (lf 1827031) (lf 92369915838504) (lf 112156629106740)) (node (lf 35737416622125) (lf 132507057873101) (lf 10939383872) (lf 136347495546944)) (node (lf 117111747289221) (lf 140204444672183) (lf 1144006672784916520) (lf 96766150443016)) (node (lf 16309199059) (lf 3162439) (lf 117653516173356) (lf 16309199059))) (node (node (lf 12282159251) (lf 1876163) (lf 136347495268387) (lf 117656066375732)) (node (lf 3557187603) (lf 110620845065368920025317422) (lf 139646432968739) (lf 8322285632)) (node (lf 12101460469257547055112) (lf 1711436586065756268) (lf 1080956277062631464) (lf 96767089967126)) (node (lf 65426781003799) (lf 3490135) (lf 95663954493486) (lf 65426781003799))))) (node (node (node (node (lf 548871) (lf 9076798002144061571270) (lf 3375457) (lf 7527091332868290822190)) (node (lf 188437) (lf 8929278100447367282850) (lf 95668450787374) (lf 139646433230900)) (node (lf 64324987297813) (lf 140203773452463) (lf 954873085252239432) (lf 136347764326464)) (node (lf 114912455614601) (lf 14093884496544902398014) (lf 95661001654316) (lf 936845490656772134))) (node (node (lf 13221568645) (lf 136903762043081) (lf 3244397) (lf 95665833754670)) (node (lf 88859811120685952419553314) (lf 7449927751) (lf 10939383860) (lf 1144014369366474806)) (node (lf 991297) (lf 2007157) (lf 1117009263874179139) (lf 9372062994310682837068)) (node (lf 1053954476615417994) (lf 3457297) (lf 117653515960364) (lf 13960249412))) (node (node (lf 3020005387) (lf 8389402717) (lf 3219847) (lf 5235015732)) (node (lf 11068532859376786292772) (lf 16040943819) (lf 963870381587324982) (lf 112155421147200)) (node (lf 1614019) (lf 69827109511223) (lf 1117024659922944112) (lf 882780298318929928)) (node (lf 12322920488879339945998) (lf 3326257) (lf 116553870213164) (lf 12322920488879339945998))) (node (node (lf 149536802717704) (lf 193520556818524) (lf 92369916264488) (lf 116553870327860)) (node (lf 3288703017) (lf 1957999) (lf 10939531328) (lf 1080980466318344256)) (node (lf 98531217821732469624815622) (lf 140204310192311) (lf 92367298658344) (lf 11811553292)) (node (lf 102762974726248130400632900) (lf 3490125) (lf 1117010363385823276) (lf 102762974726248130400632900)))) (node (node (node (lf 1204357) (lf 1777753) (lf 3490145) (lf 918829986595995694)) (node (lf 221195) (lf 7047258181) (lf 963865983540813870) (lf 136347764326452)) (node (lf 16510279830) (lf 1144045712696983726) (lf 116553870327875) (lf 1080973870054113352)) (node (lf 119310502109321) (lf 17114710238) (lf 963865983540641836) (lf 936856486444302384))) (node (node (lf 10134560903) (lf 136354006221000) (lf 3408241) (lf 1144009971320225838)) (node (lf 1384489) (lf 16040911047) (lf 6442999860) (lf 1080963973644025910)) (node (lf 11585104751532353863706) (lf 68727597867061) (lf 1144030866671910996) (lf 1144030862041055310)) (node (lf 12249052438445024641036) (lf 3195173) (lf 8321925164) (lf 118760544075846))) (node (node (lf 1171471) (lf 6510338135) (lf 3473789) (lf 131948912050228)) (node (lf 131403519221927) (lf 68727060930637) (lf 109962102112320) (lf 1117004865827602496)) (node (lf 1613893) (lf 69826975162423) (lf 139646433460291) (lf 891820483057057819)) (node (lf 14027423944) (lf 3408193) (lf 136347495432236) (lf 14027423944))) (node (node (lf 3556941843) (lf 843843) (lf 13086654508) (lf 8322138164)) (node (lf 4362477609) (lf 69826438324271) (lf 131948912074816) (lf 117654187327552)) (node (lf 1035945575395639430) (lf 1121531563521933528) (lf 918826688061112360) (lf 96766553096206)) (node (lf 1098997070630109380) (lf 3490127) (lf 1144046255204073516) (lf 1098997070630109380)))) (node (node (node (lf 1597575) (lf 6510288983) (lf 3195235) (lf 95663954591790)) (node (lf 319523) (lf 6778560549) (lf 1144009973803499566) (lf 918834384642506806)) (node (lf 532535) (lf 1657386792662171696) (lf 136350381572174) (lf 1144026463994495052)) (node (lf 128107668906121) (lf 3326211) (lf 95665833492524) (lf 972891880533196848))) (node (node (lf 1122313) (lf 778323) (lf 3539313) (lf 100060793061428)) (node (lf 1044931881915957412) (lf 108807751488355205487820840) (lf 10939760692) (lf 109956397858880)) (node (lf 4228309039) (lf 112434528969722038816768052) (lf 117656066375747) (lf 1117024657037197390)) (node (lf 1062963875027697860) (lf 3326247) (lf 963870381587218476) (lf 15839395948))) (node (node (lf 5301985295) (lf 8523604055) (lf 3383707) (lf 109957605818420)) (node (lf 130853696299174) (lf 68726792429613) (lf 112155286855744) (lf 117653516173376)) (node (lf 125907840344261) (lf 136905775538359) (lf 963862685005742120) (lf 118761215164443)) (node (lf 5839167571) (lf 3547567) (lf 1117004865827602476) (lf 5839167571))) (node (node (lf 1237015) (lf 1892581) (lf 13086752812) (lf 1144030862041055284)) (node (lf 132503030849705) (lf 61029808201775) (lf 10939760704) (lf 1144031961552699456)) (node (lf 48933166964745) (lf 136905574121688) (lf 92365419708456) (lf 11811553300)) (node (lf 134154915848388) (lf 3424597) (lf 819750793317351470) (lf 134154915848388)))) (node (node (node (lf 7158066364012550996100) (lf 6510288969) (lf 3178857) (lf 1144009971319963694)) (node (lf 88255274414891845003001860) (lf 7449944167) (lf 4496818228) (lf 100062001102902)) (node (lf 8120705077) (lf 1085498367919587504) (lf 139651063988302) (lf 9371909871923351961676)) (node (lf 1663051) (lf 3547567) (lf 109955995041836) (lf 129754184122416))) (node (node (lf 92368171745412) (lf 1728715) (lf 3228023) (lf 100063880069172)) (node (lf 59926403964941) (lf 136905372803241) (lf 139646432993332) (lf 1080973869248479296)) (node (lf 565315) (lf 136355885498580) (lf 10939760736) (lf 139646433460302)) (node (lf 129756332400836) (lf 3359023) (lf 1144014369366392876) (lf 129756332400836))) (node (node (lf 1006739465) (lf 2089183) (lf 92369915904040) (lf 1080976068271767604)) (node (lf 3288719405) (lf 132507057823949) (lf 5235040320) (lf 8322138176)) (node (lf 8412670170696942895236) (lf 136905775440055) (lf 92363272126504) (lf 107761266884616)) (node (lf 1744981) (lf 3293511) (lf 6443089964) (lf 1744981))) (node (node (lf 12282159239) (lf 1925351) (lf 136350381572140) (lf 1144031961552699444)) (node (lf 7852171315) (lf 140203907735787) (lf 139648916504640) (lf 139646433230912)) (node (lf 12101532535098123534344) (lf 1711436586065756252) (lf 1116985074618466344) (lf 13959872534)) (node (lf 103367511432038939215151174) (lf 3359067) (lf 1116988373152989230) (lf 103367511432038939215151174))))) (node (node (node (node (lf 548875) (lf 8191327264458147414166) (lf 3408225) (lf 7896026214343152943150)) (node (lf 729097) (lf 1876069) (lf 95661806960675) (lf 1117024657037197364)) (node (lf 7986405399) (lf 1080995317913796782) (lf 963880277192015939) (lf 1144050653250650176)) (node (lf 119310502125705) (lf 14093884496544365527102) (lf 819750793317302316) (lf 8560081975002093977638))) (node (node (lf 13221798021) (lf 136903762026697) (lf 3211631) (lf 1144009971320078382)) (node (lf 88859811120682653817520134) (lf 7986798663) (lf 116553870237748) (lf 9150503894947532996662)) (node (lf 991273) (lf 68727329415253) (lf 1117009268907638868) (lf 1144026463994871884)) (node (lf 1679437) (lf 3522833) (lf 6442876972) (lf 118760409858116))) (node (node (lf 3020005381) (lf 8389369941) (lf 3391869) (lf 116553870213172)) (node (lf 11068532859376786292748) (lf 1941613) (lf 1080963973643788342) (lf 954875276826345536)) (node (lf 1630403) (lf 69826975260759) (lf 136347764326467) (lf 891787497707888648)) (node (lf 12322920488879339913230) (lf 3391803) (lf 117653516058668) (lf 12322920488879339913230))) (node (node (lf 149536802701320) (lf 193520556818520) (lf 92369916493864) (lf 6443089972)) (node (lf 4362477613) (lf 69826572574799) (lf 6442999872) (lf 1117009263874179136)) (node (lf 963880284776317062) (lf 2039929) (lf 1144006672784982056) (lf 1703948)) (node (lf 102762089264516544363790356) (lf 3539277) (lf 1144031961552699436) (lf 102762089264516544363790356)))) (node (node (node (lf 1335429) (lf 53332287348821) (lf 3514795) (lf 95662746632238)) (node (lf 1237135) (lf 7047258149) (lf 95668451147822) (lf 1144050653250650164)) (node (lf 135252212498582) (lf 1974385) (lf 117653516173379) (lf 963882476215320652)) (node (lf 128106595131529) (lf 140204243271902) (lf 95663954444332) (lf 107763951239216))) (node (node (lf 13355786375) (lf 778333) (lf 3457393) (lf 1116988373421981742)) (node (lf 2751782949) (lf 16577781959) (lf 13087014964) (lf 9372026953419035902006)) (node (lf 4362592311) (lf 66528305913909) (lf 117654187327555) (lf 117656066375758)) (node (lf 12249124504285601153036) (lf 3326245) (lf 139646432870444) (lf 1044953874765250648))) (node (node (lf 5301723147) (lf 6510338127) (lf 3506557) (lf 136347495432244)) (node (lf 131403519221903) (lf 68727060930605) (lf 109955995164736) (lf 112158508154944)) (node (lf 97926681079912863791333380) (lf 69826975031351) (lf 92362466754600) (lf 972885277557686299)) (node (lf 16107839692) (lf 3473729) (lf 8322023468) (lf 16107839692))) (node (node (lf 5704425491) (lf 876611) (lf 4295327779) (lf 139646433083444)) (node (lf 7583703081) (lf 61030076637231) (lf 131954482479168) (lf 1080981565829988416)) (node (lf 1646665) (lf 136905708437736) (lf 92364211748904) (lf 13959806990)) (node (lf 118761551708356) (lf 3539279) (lf 136347764326444) (lf 118761551708356)))) (node (node (node (lf 1204363) (lf 66526963769429) (lf 3228003) (lf 1080959575597252654)) (node (lf 1351843) (lf 15906676901) (lf 100066497314868) (lf 100060793143350)) (node (lf 450601) (lf 1657386792662138928) (lf 10939760718) (lf 954875279510765644)) (node (lf 8560262142083443769540) (lf 3350935) (lf 1144009971319816236) (lf 13960085552))) (node (node (lf 73735) (lf 778315) (lf 3178869) (lf 100062001020980)) (node (lf 1044928033423917192) (lf 108807751456828358694338600) (lf 8322048052) (lf 954873077803057216)) (node (lf 8523341879) (lf 136905641320661) (lf 1144031961552699459) (lf 131949717749838)) (node (lf 114362968260804) (lf 3391789) (lf 100062001020972) (lf 16510484598))) (node (node (lf 9961593105863866925062) (lf 8523604047) (lf 3473791) (lf 1080973869248479284)) (node (lf 1071953480082833550) (lf 68726792233005) (lf 112163272884288) (lf 6443089984)) (node (lf 125908377215173) (lf 140204444672231) (lf 92365419544616) (lf 1703963)) (node (lf 5839151123) (lf 3195205) (lf 112158508154924) (lf 5839151123))) (node (node (lf 5838659603) (lf 1925349) (lf 10939531308) (lf 117654187327540)) (node (lf 16107577518) (lf 69826438094895) (lf 8322048064) (lf 131948912312384)) (node (lf 57730333745221) (lf 1024123) (lf 92367298756648) (lf 1703956)) (node (lf 1761367) (lf 3359063) (lf 95661807009838) (lf 1761367)))) (node (node (node (lf 4630683653) (lf 8120967257) (lf 3211625) (lf 7822338317239982850094)) (node (lf 125355601207458) (lf 7986815079) (lf 109955995164724) (lf 1080963973643763766)) (node (lf 434217) (lf 8892402629997261095088) (lf 116554675683395) (lf 1080976068271931468)) (node (lf 5302231115) (lf 3195149) (lf 112155286732844) (lf 130853695766576))) (node (node (lf 109960357789828) (lf 14899888330) (lf 3252619) (lf 1144014369366392884)) (node (lf 59926672416781) (lf 132506789159081) (lf 139651063988276) (lf 1117002666804314176)) (node (lf 581699) (lf 136355885383892) (lf 8322285635) (lf 1080980466318442580)) (node (lf 61028197556295) (lf 3457327) (lf 109955995140140) (lf 61028197556295))) (node (node (lf 3288457229) (lf 1585320401457348696) (lf 92363272028195) (lf 1117004865827602484)) (node (lf 62125695688749) (lf 131957302051044) (lf 116553870237760) (lf 139646433083456)) (node (lf 1630279) (lf 136905775308983) (lf 918826688061014056) (lf 108860778528776)) (node (lf 46734814781461) (lf 3457353) (lf 131948912164908) (lf 46734814781461))) (node (node (lf 14429905047) (lf 1892515) (lf 10939760684) (lf 131948912312372)) (node (lf 64324987412501) (lf 140203907735783) (lf 139646432993344) (lf 1117024657037197376)) (node (lf 114912455614661) (lf 1711436586065690716) (lf 92367299018792) (lf 96768029491236)) (node (lf 103366625961301253300994070) (lf 3391835) (lf 95665833541678) (lf 103366625961301253300994070))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9076798002144061571222) (lf 3440993) (lf 819750798014988334)) (node (lf 1261056275651919880) (lf 7315726437) (lf 95668450885678) (lf 131949717749812)) (node (lf 12282282134) (lf 1144046262788374702) (lf 1117002669690388552) (lf 139646433460288)) (node (lf 128106595147913) (lf 140204243271902) (lf 95661806960684) (lf 96768163708966))) (node (node (lf 4765048839) (lf 119311374647496) (lf 3244399) (lf 9150548926545760272430)) (node (lf 100617059377319) (lf 6912794663) (lf 117653516083252) (lf 100062001217590)) (node (lf 516139) (lf 68727329415221) (lf 116561319788628) (lf 963886874261880910)) (node (lf 59928551661581) (lf 3358995) (lf 131948911951916) (lf 129755526299716))) (node (node (lf 5167751181) (lf 8389369933) (lf 3416479) (lf 117653516058676)) (node (lf 1433647) (lf 68726792478797) (lf 1144014369366499382) (lf 963882476215304256)) (node (lf 1663171) (lf 69826975260727) (lf 1144050653250650179) (lf 972852292208517128)) (node (lf 100949364644899552838074382) (lf 3350935) (lf 6442975276) (lf 100949364644899552838074382))) (node (node (lf 82814444134824463330082835) (lf 193520556802136) (lf 1144006675268616232) (lf 131948912164916)) (node (lf 62126769446957) (lf 62129856700463) (lf 13087014976) (lf 116556554731584)) (node (lf 1035937878814244998) (lf 66528440393833) (lf 819747497601056808) (lf 15838576652)) (node (lf 102762974726248130400632852) (lf 3359055) (lf 131948912312364) (lf 102762974726248130400632852)))) (node (node (node (lf 1597573) (lf 5973401685) (lf 3539297) (lf 954858784151830574)) (node (lf 14899396750) (lf 7852630117) (lf 1116988376039227438) (lf 139646433460276)) (node (lf 4362526773) (lf 62129856946281) (lf 10939531342) (lf 1117004865827618892)) (node (lf 119311039013001) (lf 3187075) (lf 1080959575597105196) (lf 936857585955946544))) (node (node (lf 13355835527) (lf 761939) (lf 3482023) (lf 100059853537332)) (node (lf 97318121808009) (lf 1908841) (lf 131952334995508) (lf 1144014369366966326)) (node (lf 4362592303) (lf 68727329300533) (lf 1080981565829988419) (lf 1144031961552699470)) (node (lf 114912724082885) (lf 3211559) (lf 100059853537324) (lf 14497218648))) (node (node (lf 3154239495) (lf 8523620447) (lf 3539325) (lf 8322023476)) (node (lf 131403384938639) (lf 62129722466349) (lf 109964249595968) (lf 1144026463994478656)) (node (lf 97926681115941660810297348) (lf 113038991888536552793096246) (lf 819747494782402600) (lf 972885279906660420)) (node (lf 16107839688) (lf 3506497) (lf 139646432968748) (lf 16107839688))) (node (node (lf 5704425477) (lf 942147) (lf 10939269164) (lf 1080980466318344244)) (node (lf 7583834161) (lf 69826438291535) (lf 136350381572160) (lf 1117010363385823296)) (node (lf 48933166964805) (lf 1121531563521933528) (lf 954855485616947240) (lf 129751902421006)) (node (lf 134154915848402) (lf 3375445) (lf 1144050653250650156) (lf 134154915848402)))) (node (node (node (lf 1335435) (lf 6510288981) (lf 3309923) (lf 1116988373153087534)) (node (lf 1368227) (lf 16443547813) (lf 4295393315) (lf 954863182198341686)) (node (lf 991287) (lf 1657386792527921200) (lf 8322138179) (lf 9150548943038434689100)) (node (lf 8560226109437932765320) (lf 3416479) (lf 100059182432300) (lf 118759067680816))) (node (node (lf 335881) (lf 680011) (lf 3162487) (lf 1080963973643681844)) (node (lf 1044931881915957384) (lf 136904835899561) (lf 13087244340) (lf 963880277192015936)) (node (lf 8523341871) (lf 136905641205973) (lf 1144031966183538774) (lf 1144046255204073550)) (node (lf 129756332400842) (lf 3457325) (lf 1116992771199516716) (lf 129756868477016))) (node (node (lf 11745222795) (lf 17114587351) (lf 3506559) (lf 109959484866612)) (node (lf 1450033) (lf 110016382146554406048989228) (lf 5235015715) (lf 131948912164928)) (node (lf 125908377247941) (lf 140204444672215) (lf 1116985074618040360) (lf 90169080578056)) (node (lf 14430150867) (lf 3342661) (lf 1144026463994478636) (lf 14430150867))) (node (node (lf 5838921751) (lf 1990885) (lf 131952334995500) (lf 1080981565829988404)) (node (lf 16107577512) (lf 110621361578709332567834670) (lf 13087244352) (lf 136347495694400)) (node (lf 48933166948361) (lf 1040507) (lf 1144006672785080360) (lf 15838576660)) (node (lf 65426781003847) (lf 3424599) (lf 918829986595897390) (lf 65426781003847)))) (node (node (node (lf 4630814725) (lf 119311441764553) (lf 3178861) (lf 918829989817319470)) (node (lf 1026913085091496068) (lf 7047274567) (lf 112155286732835) (lf 1116992771199598646)) (node (lf 991285) (lf 1085497268139327664) (lf 1080980466318344259) (lf 9372026965513663807564)) (node (lf 15772262603) (lf 3211535) (lf 5234917420) (lf 134152230699056))) (node (node (lf 109962438189190) (lf 6510321749) (lf 3449251) (lf 109955995140148)) (node (lf 59926403915789) (lf 136904835670185) (lf 100059853537315) (lf 109959484866624)) (node (lf 614467) (lf 2023543) (lf 139648916504672) (lf 131949717749856)) (node (lf 12322920488879339946054) (lf 3506479) (lf 112155286831148) (lf 12322920488879339946054))) (node (node (lf 149534520999944) (lf 1585320401457348696) (lf 92369916002344) (lf 112158508154932)) (node (lf 4362477615) (lf 131957302051020) (lf 116561319460928) (lf 963886874261880896)) (node (lf 47834058006599) (lf 140204310421687) (lf 92365419610152) (lf 118756383326216)) (node (lf 48933972254741) (lf 3391821) (lf 136347495546924) (lf 48933972254741))) (node (node (lf 963870385950048390) (lf 1925283) (lf 139646432804899) (lf 136347495694388)) (node (lf 3557072917) (lf 140203907735727) (lf 139651063988288) (lf 131949717749824)) (node (lf 119310502125765) (lf 2089087) (lf 1144006672785342504) (lf 13959987236)) (node (lf 103367511432038939215151126) (lf 3440987) (lf 1144009971319865390) (lf 103367511432038939215151126))))))
set_option maxRecDepth 524288 in
private def p12589 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c409c47f184421f1a2edc3e10bb50abe19f836d055e0c52183c3070271106609b805308311dae12c807d011d15ee12d830887af014c030425584aa0f5a092c57b0ae6049437b4029805600a2231c35902110d2e015807e868f0484231410b86ba01f408542b1868e0d2c1c782b08acf04840898566871b0d8c1c6457b824604842bd42fd8ec6016c3b542fb8fa20bec17e43d984aa0f623f7c0a702111f5611d81b88f9f057c0e0471d82a206ea2dac1130b69113e3f5871d089e179a0a7c357029d0d860a887d503d50d7e1b0835e8b1b037c072858c8333039422741958332065401687ce805300a419e47ed82a206ca3f5c0ef01ca179a1c3c25b070d0c0e18182828fd3037c1d647e78fce19221afc35f05051f9e091867e8643073419047e5808e01820f9c22503e51f8e3ee83128fc30d641c447dd85c61f42227c3fb0fc2113c093879b873604e22bfc79b0afd032602980c88fab08ec0d9440b8596102a3cdc1210df507ce0a881f286b70d4c1ad828287a7011c22143a986ee0ea21dec2550779019e0448066872b04d41e9409f848a0e52012c025013d05a601281688f1309041314771814e041a1e9c25307a510d6127826087ff0bfc3e842ad84c20ab41c1438984b60e221aac35508690bf612d87d107120bf421a429385820bda00fc01f05260ffa229c0130fb911463e6837c85b30b6416d8282840f09641ae807d040d0b0e161823c87f309041fc43c1849e0f04223c2ad04c1110e071803700c90ef605c805307791106125824f0de50ef606d813705ea0ef21e0c135078110fe1d2840e81ab03cc06a443d839e06ea06ac0a701a9079e0e9820f03cd10be157836e852f0a5c050442d86ae095c1c4409b8482111404d4429814e04321c5c2ff0715034e05380d288330bd406444178f760e0a20ac243078d103605c80db0fc10fde1fb8448874f03241d381c28817091c1be44018efa1e6c04ec29501390ff61ac8388842b08fc10a825c8783093c1e043fb848e026a1fcc19d03590f76172825507b90fde1f981e687e304c41c143eb85ea1dc21f0c25507c10e56198837a83ff0e540ff43e982ba080a14cc30706f906a614c81a887c71f041c243e185ca0e12102c1d704090f7e0ce81c287bb10a41c243d985ea0e121ebc38507d2070a1eac24506520dea1e9c34d07050f061a18382874f0f041f6439587f2115a14cc3a70899077e14b809c82c3112c1ce81ac81a3029c068402f805e058207fc01f0526077c07f83d7072a02420efc1df07fd027e14c809e873f09840ba840486cf039c1e842b188360ac20b2c02d02c90cf612d808e853f0d9c1594291867a009a00ec29f003909c6138839e82d70c44148409b86ea05aa048c0910135028e04980a287070ddc1c1438186ee0e021e3c37508590dee1ba837a86fb0dd41be438586ee0e121d2c3d307490f16206840a878710341f543a7881a0f8a052c3c701490e8e1e383c2800f1004003439d885e0f821c9c42f07b90e4621783a282eb111c0ba412b888e04aa145c44707bd068e22981a280cf114c033427188860e7211cc41904e1078620b827083bb105413841a387f608e20bac3fd047104ae1e2812a80cf0e9c03340078722001a052c393000d009e01380a482d302543c44167828e068a050c0950141027604a809c813f025404f4163828a05a200ec175003905861558166829f095c1c6401d803a1f54228828a829b007409e841d0836110c22083d507b205340a7816302c207840ee8251033a08e41fb81fe85c3111c1f8428b82760a2c17043ff8276053a1fbc3f7087e0ffa1cbc39707e10ece1d98271078e10621d4c24f075110862218420884f10f42134291817a0a440d383da886f05b401e43db85820b5a19ec33d07b510d61a882828827110c209827087630d3c21a8441086d029604982a701490cf620083b082b705140c0815a8677075c10342e183be053a13bc33d04ee0cea16fc2e104ea0b7a3f0c375048e011c0b582d5018a112c1dbc42f076d0cb6195832d0dcd0ee61e983b8856b0a7c15a47df817203223c4c29901410ef6064837707790a8614f82a10f110c8616587b283b3076419047dd80220a0a3edc13d004e058a3ecc1e308920fce21f83f28f8b0dd43e2415b8046056a222c445072f0e5c202826086f30dd41bc47d7805600f23eac28b02ea0ad23e9c19d048206aa3e8c25b071500fe01f8260836b05440da445584ae0d8c1c443ad825e04e20b5c2d506f90106131803f8272102c20683ce80130104004803e806300c40b543a984c60e14156c7c10805080621f83a882d7051410082ad02d50eae15a841d08860eaa1cac395075905960a2816482cf05140b343e988aa0fa21f3c3e708a6100a3e7c14502d51f363df82628f97114c1f34423887a108a3e4c44307a90fd622983f4876b111c1da47bf8f8610121fcc40d07f111461ea8443083910b6195837a88530c4c228845308510e661cc842c88230ddc12a82e507010f461bb82e50f7d0c260a3814904790c1e3e183ca84f70c1c13d830887370e6c1e843c187360f021c7c38f082209c21dec3bd070911562178454877b115421783bc8777114c1dd47c783ae07ba3e2c31306fa10ac3e1c44708891f0622984508f7f04c412a83850f7b04e43ddc45108a60f22133c24d04c50996133822d04c9) (ReplayFast.packedGroup 6 0x3400880950fee202a181c2bf06dd0bf6088811309310bee259811909e50b66031843f04c50716128815f03890a9e34e81190c6d08563df8214853f10fc031429d84260982144c24b00490a0e097828181be0102012c23f04c1003e00780248037003c00d4279801e0c0a12ec00f05f50926007835e8423003c1ad41bd801e0b620d9c00f050506c614e8289053d069e121824f06e5052612281b0828f051c0a4859d0596169a0a4c2d5059a196a0a3c65f0b560b3c343414381de010205dc0bb0dc2083c37540cd81ca04e2009c25306ee074c11f825d08061f041fa8383070207ec09481bc801f069c0a1800f0416004c3fe830f05fa03342bd83070262093c13184030f820fc4020833f01de0cd415c836e8027051c1918012828f09e414083388027050c0098119096d004e2bd8143001e082c121837b089a0f1408982630492093c1cb80130991050e007820b042e15ec26f84ff0ffa093c27b832304861f341bd400f842215ec27b824306d610143e1814702860da4276830908e60a9c1fd82c509aa06cc0e484cf001e052411343698af613dc27f824f02e211ca184c25906110846108857b06d10dae1b58260842304c41e880e5042204e21e8c11908d50ece098824f048600fa1cec35d08510bf6105800f05f905260a1814904860dec19181f0872f093c125853686d7093c1b543798486098a12ac13705ea014c12a4373888a0df21b5c24d0a350da608c84bc86ab04d41d44351839a1eca1a5c24d04bd0cee0778062866b085c290431f84be0e7420441a7895a046427341798f46069c3b2416f826202c20a2c4050f86027a007c00f028900c6018844c828b050c0a2816e802705140a48178801f05b4009800f00790c3e10b821d0a490c1e10b852a85fb085c28142b7859a0a9e121837c853308740b941bd837a068a14bc243052d0a4614882a6850f0a1c18782b282ef0b2c0c441738262090c14c4171859a06220b7c16f0eba1e840bb87aa82df05bc3af81710f4905be0b781730eb502b60568786854f0a9c3ed42b58262094c20b87f280ff093c03f83f0839f073c3d741eb847607aa156c0390ebd0aa611f824b072e079a150c0e702710a5e1278263080610143e087c307e20dec19f8296853310d405884050f860da41bd429581ce0b34142c2990271084601883ce803b007404c877e83bf092c10882608363027c19883f6832b04dc058418f826e0f620c4c24308a1060e10d82170d6905e61ae82028257093c095826082cf087410985e282c709cc0b1414d847607ba03fc07f08ad04ae1f18402824b036c2e74115849e0fc2081c0df01ca165207fc24f0262010207ec131075103de1278262819b090c11f85268197090c11f86e68177085c10986de816b1164072845e8163093c15640af812a025c05840a381b6184204ec24304821b3203fc3c504c501ee183837a80d3090c120823f0e2900c61e282648053086c01c8178804b0cd43ff401d804a02740dd401585ce1da2005c0a3001604943f08114801700c400a87eb00161de404187728017023400a87eb0156028c1b287e1085a0bf43b9875900520d2c3ca800b007a0afc0c7818303121e643cb8791003a1e3200ac01501ed016e3f0842d00fd005600a8031900e1f9a00ac0a301ea0e2412d87d1019a023c18082a90fc210b4184801506a20d54229801900fd0056051825b0fa203d4066808f0fc202ec216830101960adc018834b00160052018c0b500f616d440482cd0ec21d9c02d876e802b0adc14280a307120cfc12d87d101ea033404780730fc202ec216836500620c0406580ab055202bc014803d069605b400a8069047a059c0a980fd032a082c404856706ea1db43d887a90eaa1dd43d180510542053415a40fd82da063c0d885b510120b343c087770f6e03fc3d340bb8d561bd4087867c814702ec051857e81db096419d40bb814603b41e883dd014603b4098813907961f0c1e487c101ee0ddc14a85db0e92040c2be80990efa10043b181df01761e7c3b980fd0255040e3e182cd08020de40818772852b03dc07685790bce1cfc04c844f013e1df439e816983be02740b486a68147028c402868281470a5440180ef07a2046414a409381260ecc0514295852a1c7214bc32306d50a5621583dd0fea028615d80f3014e02dc0598021052e02841b98295063e063c3eb8770902301c40f3480f817204aa38ec71d0c9110ae403864887bb1fac37c86f50b8e0b3432486fb0daa0f741728127062610ac1da87c3018604041bc41b7837206dc0a881ce8fef1fdc058480d857a0c6a404c8090d01202e04a80970165202608c86f89007200c33e48078232047c37b480582321bea401c1190de90f4632483d10cf91c7608881190d35032617180c883b30cd40ec42dd83921c720dac2dd047606d2181c337066a0c0a400c13507c10f461e886648fff0cdc14147fd8292050c0f545db8bb6179a3fdc13107c10c0e18083028ff300e403146a7837208ec0f845678d4e044c36a4115822a159c34d4115822a159c2b947eb8fd6171c07486f48aab087c0eb82dd82a207b203dc29505b901e60eb821f02a207aa00dc07b00f2006a076c0ed0aaa03a42bc40ed81c603b42f345b58b6a171a082c105010d1fde15f803c8feb184c2e386fb077a1b522c6c58d0c26037c06d85c68fe7)) (q (ReplayFast.packedGroup 6 0x1f1c121813f02820dd412782630806068c094840f07360dfc29184dd02860a5c0a482bb0a3d00960128073010203b40ad83770486043c127813b028204f409f839f04c2101420482e1072603dc01f84f100521334111874d0ea205f43a9403f848605041278261080a0b8407b813f06ee0e7c0d38129016204ac137826b0766044c1a7843908761084213831104860984207839b080a0a2c20187cb027609ac134826d0fd200fc17c82d7037a01743e9415b82e6056c26e41738486043c127813b027a09842028409034e1f0c1c9837b0646056c0b984d300f200a4266417385aa11c20adc243028204fc1bb824f073e098420287c306f604a4058826f04d609a408c817302260ec4199410f894e046427040ed82b613d2039c073021e06142a2402f81da082410f802e830b01cc087812309e9060608984c6821f043c11684f10486126c1e3844d078a02dc26d411b8a12142c03c8500821f14e4272811b095501ce012810f00e610b4270407380e610b4299407380e610b40c0852f07fe1f44245850d05c602fe06f80be8303090c1ba8141027e0994077840f073604e4094839f049a1432039c52d09560d5c12b838700e614740eb822104060b0c155800f0fe105fe09e813f049a06fa087c0250a6a152c0bf84bb0442075c27e8207021e131a0bfc52902fe0cc425d417f8a521504121813b0282078c1f984490319020e12681c0807f090c1ba8141027e03941cf8129007d01ce1228246804b0094040824b00e6020c26e84d3093613d41ba824302c613c409d8141027a04fc130839f08120e4c01484cd02a208943a64163848606441e3408380e6020c121815b823212d2041c24b010604ec09e826108120e4c01481190276050409f84a1093a05440b1839f02b61d320b1c13b0e9e056e112822c80e7092c039408382321292039c0730106046402384688107011c2384073827604fc1208072804b0094040c4e5023212aa012c02504a6076c0fa813b027a08fc041815b0e9a1d2c113818501021d0a0adc025010608fc12981db03ea04f40b182270ea2056c040874682c70094041823f04a604f40b1808184c204ec0a0813d080610141fa82e103fa02040f2416382c61d440c5874482c705fc0c0874682b700b40b1815a810708fc1298377028204fc1cf4073863e06aa012c025048a091c09d814100e607941708405051212aa039c245048e050409e84ab0496020a012c141027a04fc29e854b0496009420187cb07ea07f40fd8073067e0cf41c3804b05c6071c28b4083804a100c1fa808281ef04ec0a080f68107020c0fe42478276050404f83310fb108ce19f81fa8353091c09d813f059606a4205422d82460464258421186460df41628360837b04f409f81c083670c8c03c41498a52137423080eb0fe503de194824503c5032612c8204817f014c097824d045a010205ac1c30462097a059c21d0db1025604a823104a902be10b809f0292113411983c5003d02b608881130c99025609b82f50751023e12080f680af093c1bc400d801a015a007c00d001d006e006801a8077003413c4027801a097200cc00d0491005e0068210802b00340de40118366003605a8011001a02b2008c00d002a117c08c845a801b00340478019002e009c07980d7002200ec09084668077005c01380f30032035c3f983cf078a02dc1a340118a32016c287400d89c6006400b802708de1364079845f001a004404a8243016e101420487c307220df401d8037012f110c05f8756811f005c1ff80268033005c01384f301e60062013c2fb004e002c274846f015e05c2013c00b01ae009c047824307961f0c1be8097059a03fc2404097879e0f1405b8510811f1fcc08c84b8804f002c06b82fd012e1f44171802700b212bc08f854280b3090c16687c4804f048c23d40198242119200bc019090e0064008801701ea016426c80b300a61f4418c876c8033023c00c80270921023e00c808f004e11f2047c0d7025e04e41e483bb003202e404780c9004e0062064c5490fa2032428a408f825e04e41e487c1031e145402dc24301fd006629d848d08ea143c1de8018804f090c06b80ff0033035c0088017004e096c02c808f0032016c08c84a880b7090c02d80b7049a101402087c3025e0634241832b091d016e24484a30a2604bc195807a8033004400c805a804f124c29f8027075902de1218266816713ec26c827f04fa004400b84870616016402983ea80af015c00d877080430aec07980b7004202ca143c41d05360a1a158c3430561094612887ce845b04bc116823103861e6c1f64305825a0af61268040816b035c00a80b48523102413340b5816a03ac071846e850b090c142420f865e0c9c11c4097812e118a0c9c03902f506463df81de831b090c1bd41878f861052083c24304c102be12684d8804f090c1e783c504ce146200fc21700490056183880b012e0c3c00f84ef09960af408b84c1002a03440468106803f0c3c18380af101602ac04b80950226048c28382bd032606340c38191060a1e3c3c1802705220ebc3bf87930f161f24107801e861f02bc0068011086d0c1618284e901d211ba17ec2fd092a046426040ad812e0254056877c843308641e0430983921fb2182c0e501de11da00ac4e9090e038413f827d0022005c02c830509b2014c00a4307812e) (q (ReplayFast.packedGroup 6 0x15d40be803901ae0b14171880d0d7d061e12085c1030e1732134c8010b81095e126811304ad09761e9857484af1abc0a485ba84ab05240bb85c884a71b6c05786d081bb1a2c1fd85a880b30b9c06e80588493093c2238380806300c415b41618482058211ac62d07f616420e5c223039506a602981a8845b1cd41fd85dc83c715341fd8562810f09343c4406d80da021a06fc0df03c50836106828880270834009420584260aa20f0c12302261a920e3c2cb06f9070609185a8837b1a841fd85ae82c305241fd82d5046a0582034c03902fd01260de81c700d2012408c85f680930124389871100b603642e84049849a070413182430baa012439241c18806103c3e0839b031e08442eb4069838e06f4034861f0226180c001861d015e17da034c1c7037a01a421681e080d30934034824302460812034c24d025e09642ea80d90422070402083c906ae053c11880690f960b8c0eb822107d206fa102c12f0082036421685d2838f06f40e38025804a08142c486250c46093c0a44205849a08140a481190b05081608c85fc804b0904012824704c6093c08641c7837a071c10285890332188a102c241049a098c20187cb040a089c0a4822c844f044c30341c7837a089c0e38123085a10342ef4247881e0e6c3f441c7885a071a11cc1130b7108b60898584844f04bc120824d04c6010420180d90f9608140918113085a16da10ac113054d0096120824d004a098c207839b023216b4108c12f01b204e20dec193085a06f436180b30db6099420287c3041f0fec2e041bd813a09340de86cd0d96098c20287c30413105432041bd813a06f41048187849a098c0a484050b96061c2cc4209849a1c0c2e6821d04be10241c8804701b60f5a102c259071a1dac171804b02f9080e09181130b6d07f609185ee83db1c7c15b872483c7078c30a80e90b0d078e07080db0b91076e2c380470c15064e0c981db012a06f20edc6db03b618320dec1bd0c310496092861a83c3048c38741dd822616ea0dec60d0b0e06f430541db8d8610342e041c782461ce20e0c1230e4106f6126814883271c1c30d85cf081a1b3a086c73b0bc2066438940df81de037c072858e807b095c1c683630079000e03e83630005033e3b5807d007b033c086402d84ca10fc02f402b8436064a011c1d7004600ac01e4023804607b2015c02b005a08120ddc257071506e63dd87e8835709340ce81c083530b8c1ef41a383ae0646110820683171dac056c191015a062c34f4117822e1ee20c8c0ad0246046431c418b823e18ba08bc1170c9a1c0c19886e4822f0cb432783290c8902b608b80ac819308840644185833e06e20c0c6dd00a6186a0bfc29f04c905f612683de82e7044c08c863c815f01c4057406584ca10fc032409f8d9a1b1404f864082b7099c336415385fe053a0a6c06d000d049e07b841a818b090402382cf024e1e2411a81ad07ca0e6c1dc80c4824f101420783b50736031606281270541031602382cf0189034609780d0828305041ed41498486098c3df83fa827b109c09e4141884604f2000c001041d024e0008092827f000415840a58002029209ec00103b904ee00081e082370004209410f800208e207bc001071d001e0008006818700e4032407b839208941b0400d801a1bac08c8674801b03dc00680c30486046c07280ff00f60ffc08c867a80f703940918199048604ec087812f0fd201ec0208285079e0c8c12682c5078a1c34132820b042e086c393870903920d8208dc243023604f406b80eb0aa6044c2d983ff0bca03f417180d2827b090c07f83ff0bc9046e121811a827703fc314872f025e0af208dc58b00aa1762087c6210c4e093402087e101a304b430240c381ee00340688091023219da048c0e50246090c14a8059056e0b3409381210232112c22683b707320f1406280c3062e0994022828d01220a6c10d83aa81a3003408c85a280ab0934141400d81ee1b4c02a800d0b8900861778381054a06fa006c24d02e21bb400683ff0de50036121824d02e202dc20287c306fa0b1432383c70dde003408e8570801b1bb407982bb001a1a641aa82e3063500360538021001a034202ac6d30b8a02dc2048391080a1f0c30880950de6014c126824302e20154206837b06fa1bb403186c7058a00e435b81c905ba06ec36f81530652009c37740f78de2046433c40ed81ca03fa051c24d02e10216171835481030544115814c80e708441bd405581ca028a024c131031e03643de403f888a0f1a017c21507a9009617a80fc800b0b9407e4003870e075c12d802f0679000604080ed004a00fc109821d042e082c00085470a5214d427e81d7040e0602000c025043a000411684f0800300941098243000213841ab838709b60b8c0874001804a084c0008119094d0006012820b0436085c109807301ee03bc0d4824306ae0e1c1718059021e00041e587c306f60c8c08d400181de06a4012820b0fd2021400083a1074a1f0c219837b062a0c8c217400181de001400180010676019402a82710091043e13383e702fd03de28f852f09d6075c1038113098901ce121807307fe09343f0842d09861384245812d050101ce216850c807f00fc1278243004a082c10984e10262050c10d821d0a5e141429882b9052d00fe012820b042e0874127824304c610143e1837b0646) (ReplayFast.packedGroup 6 0x15e1a981d88093012402d87e100ae17f202dc049022618ea02bc68f012a19aa024c05700921f842ff824301da160a02bc0490fc2090c3f483cf078a015c0ad40498486044c2f987e9079e0f141338632807f0ba4177811a800b001400c803f02220184349403f80c21902002c0010fc20064002800d00b600fc32040018032000402480050e36084c1258725020e10143e181ed0bad011e109824f026a0d34023822f0161016e09181488093006402e8001000a003400c8049003200f410984050f86019415b805b0b7d019636481190cb5016e098805b06fa0c4409540018032000402ec24300931b3408c865e808f0e5403b817480030004023801902321982023c001003200140238131061a00640248213007a05bc0958405081e0d141a4834d0f860e6c08c865f093e18c40c6837d051e0b040a980f70142107c2fb821105ad0126002800c808f011c109816f06820522023c71905321c5a000c0190d9e0064002800d008e190401e84030f820e54349803d080a1f0c04f85bf0d9a084c0d382c9007a10143e1837b064613441da824f06ee047407d81010ad6028430581370172065406d880f01820cfc1a480890116011409480010d62029401c804f05b1011e00c808c807f1b2c0b186cc8067087401f40258d2a057c34840218662204200cc0050042009400c8049001a017401982150472039c0624033839a090401e840907320d641c382e3006603bc1898119028d00ce120803d080a1f0c14584030f96084c125822d0bd206740df812101ca011c0ae815f0b0201943e9870b0066052c15f819680bb092c3f0808e8093090402e83cb079e1f0c1e28087007a012202ec7d105c61f841ff824100fe00f420287c300ba044c1fd87e90b0901fe0688113027216cc06c860480bb089c08980bf0d5100f6125829c803300940108241000a0064006824b04260984202840f0f860e6c1fd8123042218b407280c507fe1d0200cc025004209040028167001a092c13084050f8600f4101805d05be026c3e88389060200640e687af0f6608a4115815502f1017601e82410496098420287c308061f2c091830d06fe090411a85ed08f2177c17f837d031a0b4416381210aae0354025817d03560a8c06e82f7064e04f201ec2410496091c130402580420904002800d0496084c12f8403080a1f2c14587c3048200f40ce802500ba011c1fd8083035901763ee805c804b0ffc3e881a902c10086010807f02e60094010812100fe048c08c868d0b5a159405080e5018a1a22012c0250041026e2c781c70b25023e0bb821480ff0084047840f0736046420287c3048203f41718005001a01fc1a680ed0b2e03fc3f4812101ae160c06981e280430014006821308820084383809b0b9d024e08886a280430084002800d0882090404782550806101437f87c10f961f0c086803c8043001400684410376023c20187c1072a10241c884050f86084c0de81c103260284010809b04b9008604784030f8210143e187cb007a067401080c7011e100c3e08395080a1f0c0de8365061a084c120846d0b9a069c1bd82c705a20c9c00080f70746106c08e8551012603c415982bb01e6029c3c2416183b618640b08586837700140068213088206ec08f81c18b32026c32741bb8b96026c381418780e208120bac34d03fd04a61128302821b0ddc0ce82e508220f840df81f7025205d2024c5d907f61cb201ec20f0db50016002803d00c2001401e8049021a09ac0a9c12102321572030c11900c10436002803d021a07820a4c1190cb9043601e800508aa048c39085d30e46027612180ec807b001401e8005009204340a986cf049e02743668263080a1f0c1bd83230fe2027a071c03701c605fa086c005011b1b2c10e8265080a1f0c10486cc80c3044c318403d8d9a16fc36480a30d850016002842d0079017612085cd0b92170416582670806101420487cb05160e640be83f900ba0c4a01ec049000a0184086808d029200f43b54149848203940628123054e0c14399408d809200140868149040600f6046803c82931dac101410d80c20522041c2cf0dfd018600281bb00910016041824100920434002806103ba039406286ad025a0104126873680c309043b5804b030e039402380c500c21cdc1c88290830f1dac02585eb0bc203bc12681fd05b209ac0c340058106090407681c1010609040868113054e00142d841c18106090402480ed04820702086c1cb0092020c186826d04ae04320e5c083048203b40418049061a09b4101808f080a1f0c12080fd05c603fc06b80eb022616e42a7837d05760b1414b81cb063909b612080c70ed6012c136810d049a099c201840508121f2c3e1839107be06ac151826f01ca1f92137c5f108fe0df41bd82d1058e0a4c212811b064e16b2136c24101da070608c81c104d603fc075854c84d701f41ce426984d216ba041c08302930b7c0a4804702c21bfc167835082930b7c2e483210b99020e041826d04d6093c0a486a10222193a136c5af02221662135c707008e05820c3c0370ab1020e02480830193093412786dc81071dac025807d0482098c20184090f960e440c3835d0852020c0a4825c810717042e68599033a020c057815d0192170a0c3c24104c610241c884050516100c3e5876b0096061c0a4804707a61b6c02f806107f2)))) (q (q (ReplayFast.packedGroup 6 0x9c006807d0dfe032c3738061042e04740538575067e10a2013c019049e07d410986ff01961b9c06a8263030e100c20483230f820e642e680e900c20b9415784108033000c0498003004e02bc3748019001a075c36e80b7080a1f0c20a81910e0900660018005004e00a40b1870501420062014c003004e1c042e780c902e1009e0018706803304742bb400580ba00a4013801900621844002861903ae00cc30b8221040e04443004027806204641098029006a00c4013830d0006000400c84850c1a161c30c8265048600cc0d384050812185c16982c90f860e4c06c837b0c120c9c0af802b023a00ee01d82490692049c0d8403b807e0a1a01ac019006a00c2013c029000609ec00c803101be03d408c80270f3900d608c80048053000c00c80310232186a013c61505ca183200cc03d004e02540018001006200ec00c821b0232008e05980d90d65006601d803d004e00c400c800d04b2046400c800d0006000404a86db00661b6406c82210d66008c156401982320c3404a80190006000409b824f09ae1b6c1218033034e098409581950db2100c204802905e20bac1a280d90722036c16986b3021e030c01a80450086029407c81d500d601d4033403b804e0254018803b042e0464368403b804e02541278031009200ec130403d8062009c12780950232018201dc4030f82063c08c8252805304dc20184050f821f0c1c2838306f60df417882eb068a0cbc0a040278062013c001805900aa00a400680d30232090c00180010dba02dc02d8405004e1b02014c05900aa00c40278243000600040b1803d0232100c202840909f21b740c087050f961f0c1c8839301b20dec1be86c1064e0cbc01c805b02be0714014805f02d60bb401d40558062013c057824300061ba402a872a80b3013c121800300b2015439b80910bc1013e027803080bb0464018404f80060464383403b883e0bcc07b40338486093c01940278f8601ca002c0310c3202bc3074003800600141ff8030800b009c001803b0d0e090c00285a701ca199c091824d0d0a010409681210ac202f4153403b804e0014001803b009e00341ab814f00ba090c048859f049a050c09680cf0b2d0176002814f06ae009c0018113019e18ea027c003004e00140908113049600ec02781710b2e02f42a6404f804e000c0028121022600ec31d80bd0ac500ee0018027024601dc34540278006003e325864f0c86028c2cc40058062000e08c8005085a000a002c00304b60034013804f000a003c1c586d70dfe090c05b840508121f0c1c9837d058a00ec0a58151010e1aea007c00304b6003c001800d0496013c00280270dae1bfc30a8243016e084c20184050f960fd43e1808106f61aec19181f2809f009c006824b00060c34002804f00c201740b880b70312102416283930076052c0a880870b7900ee01d807a80bb0034125830d004e001403085cd04260994204839300ba052c0a88087011501760018027001a0014027803b0b9a03a4109826508120e64186807b058a1f8a027c00d04960014186802704b6018406f805d02e2090c05b858700b6100c20485bd0f960e64027405d84961b6c30c821301c2014c173826502fe0174201803908621f2c35f804f82a2013a013c00d0006096c05d8089018a0ffc007c7d1004e0ff4171800e8113000c12d830d015a022405f811d0aea02f406b40ad800a0c3404480bf00e2032c125826108120e6420282e108061f2c37386db0c32074c0f2814b009d01fe0b885c28007037408f807f015e04643728003015901fe08f80dd015e090c006803d080610141fa87c306fa0dec162832302320014006821304b61b941c4833f0db20034125807f0b9608f404681d1061207ec0af86bc81bb047c08c87028103014c04040778b52028c334404f81c20b9c03b831303360b143ea823c806b00d4027817e81b3072411281b480b700e410d805a80f706dc21e822503d5003e13a8273001a035c121800504260b6c08886950c020d2c0298403080a1f2c17081c500421a44007807a81af044435040218d42008434b40d584ee08a408b4077849a01da069c10302490086122802081a300c42fc40c78caa05c432b40c58dc602fc37f40c18b4e16ac1218142817f051410640bd86b21fba05ac6510c9a18fc10c862e81131b9c04485c28117022c35f403b80761f42053c2e50491016638386dd0e0201642e7409f8de20adc376409b8d761acc4008690811f172413485ce811b1bf40b8870281171acc05186ba81131b8c05186d08107012c071406583f20e7a00cc1a500310126121823f0e5100c601880490be900b601c87f9017a00b2018c04900ca020c32685990c960874018864e8107001432685990c9e036c1218083001a092c0ef802f080a102432287c307220df4162864300a61fe416e863e8107193c121821d000a190c126826700b600bc20280390c8a1f0c31f80738392087c03940658092020c2cc842d0fa21f84321800d05c618bc1098064810f057c0144069843601a2041c0490c860254328408182be071412882e3046e08cc1c3407f847602040f8407780a6070a032c13301b602e412680530fbe0e9c1df8231078a0d2a030c6d70db605c42e0405d878a0f0c05a405b80a60a7c1a5404980b6012409185fa80b701240918669017e025417187d10d19) (ReplayFast.packedGroup 5 0x5c003800d092e19142cc86430c9e032c00f802f034e101420484070c9a0b4c16487c3072208041bd8325002618bc09a835501620bbc015813b0c7e00e4016810500a20134037814c8027005c002800f0b321dac050801c800f006c023824f000a003c00b84970c8a1664321864f0c5e007c0d3802f0812101c00982d3059219341c8820106920d1409d80a10ab600dc071844300a20134022800700ea01b200ec04b01c6156a00dc003000a003c00b85ad0cda093432880e502461a343478243008204b431e812101421592007c0030002005c010800f0036093c098801d0426086c00680c10aaa031a010c0170006003c00e82170ce619bc2d083670cc5007600d800f0262099420187c1081e0e6c06680170b4e1fec2cf401b801e000c00b86890b5a02443474019842e1912007c00f002f046400c80030002009c12180170036082c109821b001a00740eb8023016e10143e1837b064607ba00ec033015e090c0018001000a1b940c181c905721b4405b84050f860df4162801d01e6028418e80850d2d00762e1801d0add006e00b8027003200cc121824f04c2069c20287c306f60c8c010803500361fc4006401b802e00640138005000600040108033034e090c1278261080a1f0c1bd803501b20c9c197840907260c34088803d0592006c05580a10d22009425f8695007200ea00dc003000205a4004803f003615a422e803902be00ee01d817a803700dc00d403f80121acc2b68039003500f62d780a1023a154201ac24f048609842048391058a172c36c80290d7a00e4018800d005a012c0c5403183ea08ac0af875f02ca1eaa014c00305ba0002010c033015e1b942e18021001a00c4014402b861a05b40154031800a02843b580830add0086057800500661b94121824f04c2101417081110042028408e856e803702643ab4017804e006401980af0486093c0018001002e082c109821b001a00fc01a81d704c6100c20287c10f86081c1bd81b30135005e0018027003200cc121824f0002098420287c306f60c8c01e803f002e00c41108079039d005e00c824f004e00cc0018001034e0b141218261080a1f0c1bd8323007a00fc20187c106ee044402181b700f6066c0cf81a102ae05640d7801700361d543bd80650f69010e001808f02e21a7201fc08d0b9500f600c824f004e02bc01ac07f0dc500c604f85c4804f009c06b402b827e072411182b90f59009e0028027023a15d4050811f0e0500a60888696804f035c0018001004e00a400686ff0b9a03a43b5804b0aaa01a435f40298032001410986ff04ca100c3e086db08220cfc3f7811d0ae9009e00c824f000a)) (q (ReplayFast.packedGroup 4 0x9c08880348017002c00b8137001d002e098812f001500260048119005d00661de8018805b106400c4025804a048c08f8026804b00b408c80248003000431a403580021a6a019c0010dc100c600086f8805f000435c402d80021bda015c0010b4900a60008658804f00043244025800219fa011c0010d0100860008682803f00042e3401d8002157a00dc0010ae5006600086d4802f0004309401380021992007c0010df5002e000862a80130004329400780021632002c0010e61000e0058001802e000c000800f0036001c0048005043a086c00980d90cae02742cd40138b5202743454005800e001400d8131002e0994201840f0f820e6c08a8121019a044c19f854d0fde165a004c0070036005c00982170b42027400440138036001c002800f002e002414c83b301d60394089854d0b5202842cb40098ce216ac11f80ec800f003c00b80030002001c004821d0436193406c863e8013001c00d80030002005c004800d0b32099420284090f860e44327824306f6069c19180790c7e00b4025876b0fe202d2004c01b008e001c0018001000a003c00b85990c86193c31780b7034e10241c8801301b2028431f855b02d2002401c80968027005c007864f0c86006c0d382c5000e00a431f80390061001e00b80190036093c0018001001e) (q (ReplayFast.packedGroup 3 0x24001800f002200540078013000e002c09c83cd0722068c006833f056a00140314015803a004a002c0530009004e001801b0142005c00c801e8023006c15d805706da0dc419b81e9003604240548011002a0612007c0030002009400780270072008400d80a10025003e0178025001e042c006400f823200bc0128031007200cc198824500e2003c0f383ef0776006c0508017003e001c05c802c805f0464017401381a200d4009403984b6000401bc3fd0049007608c80d0801300e4004401b8036048408e80268037006c08c801c806b06e40c74001800200ba00cc019001d008e08c80228003044c08c8000805f) (ReplayFast.packedGroup 1 0x10006096c01b4003804a004c01180030026001401581990051001608c80128007000c00280a100350016001800f01b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12589 : (runProg 6 (evenMask 217) (s12589,get4 s12589 0) p12589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h78 h79 h80 h94 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12589 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z2235,Z3756,(R Z5521 u96 96)⟩,⟨(R u12 Z567 12),(R u113 Z2518 113),(R Z4366 u86 86),(R (R (R Z5645 u90 90) u112 112) u126 126)⟩,⟨(R u28 Z1322 28),Z2828,(R Z4559 u103 103),(R Z5749 u96 96)⟩,⟨Z1848,(R Z3232 u64 64),(R Z5413 u126 126),(R (R Z7560 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z64 65),Z2271,Z3811,(R Z5560 u103 103)⟩,⟨(R (R Z934 u86 86) u90 90),(R u49 Z2579 49),(R Z4435 u90 90),(R (R Z5661 u96 96) u126 126)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z2942 u89 89) u125 125),Z4660,(R Z5814 u126 126)⟩,⟨(R u109 Z1906 109),Z3393,(R (R Z5436 u86 86) u90 90),(R (R Z7740 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R u45 Z2331 45),Z3866,(R (R Z5599 u90 90) u96 96)⟩,⟨(R Z1116 u30 30),(R u49 Z2682 49),(R Z4470 u96 96),(R Z5716 u96 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3005,(R Z4707 u112 112),(R Z5869 u126 126)⟩,⟨(R Z1999 u40 40),Z3543,(R (R (R Z5456 u86 86) u96 96) u103 103),(R Z1999 u40 40)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z2458 u16 16) u64 64),Z4287,(R Z5624 u90 90)⟩,⟨(R u8 Z1211 8),(R (R Z2786 u86 86) u126 126),(R Z4531 u96 96),(R (R Z5733 u96 96) u112 112)⟩,⟨Z1788,Z3043,(R Z5348 u90 90),(R (R Z6877 u64 64) u128 128)⟩,⟨Z2154,Z3675,(R (R Z5487 u86 86) u103 103),Z2154⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2241,Z3761,(R Z5532 u96 96)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u49 Z2524 49),(R Z4390 u103 103),(R Z5649 u90 90)⟩,⟨(R (R (R Z1408 u89 89) u92 92) u95 95),(R Z2838 u103 103),(R Z4591 u103 103),(R Z5762 u103 103)⟩,⟨Z1857,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z5423 u86 86) u103 103),(R Z7597 u40 40)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z2291 u76 76) u112 112),Z3826,Z5576⟩,⟨Z971,(R u113 Z2612 113),(R (R Z4450 u90 90) u112 112),(R (R Z5685 u103 103) u126 126)⟩,⟨(R u29 Z1475 29),Z2958,Z4671,(R (R Z5821 u103 103) u126 126)⟩,⟨(R Z1945 u40 40),Z3434,(R (R Z5440 u86 86) u90 90),(R (R (R Z7775 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R Z272 u14 14),Z2382,Z3876,(R (R (R Z5603 u90 90) u96 96) u112 112)⟩,⟨Z1172,Z2743,Z4512,(R Z5721 u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3016,(R Z4730 u126 126),(R (R Z6489 u64 64) u128 128)⟩,⟨Z2068,Z3614,(R (R Z5460 u86 86) u96 96),Z2068⟩⟩,⟨⟨(R u65 Z447 65),(R u49 Z2493 49),(R (R Z4319 u86 86) u90 90),(R (R Z5629 u90 90) u103 103)⟩,⟨(R u8 Z1217 8),Z2801,(R Z4538 u96 96),(R Z5737 u96 96)⟩,⟨Z1815,(R u28 Z3056 28),(R Z5363 u96 96),Z7114⟩,⟨Z2176,Z3684,(R (R Z5504 u86 86) u126 126),Z2176⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2248,Z3765,(R Z5536 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2528 49),(R Z4414 u126 126),(R Z5653 u96 96)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z2844,(R Z4634 u103 103),(R (R Z5794 u103 103) u126 126)⟩,⟨Z1863,Z3325,(R Z5428 u86 86),(R (R Z7659 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z129 65),(R u45 Z2299 45),Z3831,(R Z5589 u90 90)⟩,⟨(R Z1036 u92 92),Z2649,(R Z4459 u90 90),(R Z5708 u96 96)⟩,⟨(R u29 Z1557 29),Z2965,Z4683,(R (R Z5831 u103 103) u112 112)⟩,⟨Z1953,Z3505,(R (R Z5446 u86 86) u103 103),(R (R (R Z7807 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z307 8),(R u45 Z2393 45),Z3880,(R (R Z5607 u90 90) u96 96)⟩,⟨(R (R Z1195 u85 85) u95 95),Z2751,(R Z4517 u96 96),(R (R Z5725 u96 96) u103 103)⟩,⟨Z1749,Z3026,(R (R Z5316 u86 86) u96 96),Z6573⟩,⟨Z2083,Z3619,(R (R Z5473 u86 86) u103 103),Z2083⟩⟩,⟨⟨(R u12 Z475 12),(R u49 Z2505 49),(R (R Z4327 u86 86) u96 96),(R (R Z5636 u90 90) u126 126)⟩,⟨Z1223,Z2805,(R Z4543 u96 96),(R (R Z5741 u96 96) u126 126)⟩,⟨Z1822,(R (R Z3103 u92 92) u128 128),(R Z5367 u96 96),(R (R Z7169 u64 64) u128 128)⟩,⟨(R (R Z2187 u74 74) u110 110),Z3708,(R (R Z5508 u86 86) u126 126),(R (R Z2187 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2259,Z3774,(R (R Z5540 u96 96) u126 126)⟩,⟨Z894,(R u113 Z2558 113),(R (R Z4426 u90 90) u96 96),(R Z5657 u96 96)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z2876,(R Z4646 u103 103),(R Z5805 u126 126)⟩,⟨Z1870,Z3335,(R (R (R Z5432 u86 86) u90 90) u96 96),(R (R Z7677 u64 64) u128 128)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u45 Z2312 45),Z3852,(R Z5595 u90 90)⟩,⟨(R u29 Z1044 29),Z2671,(R Z4466 u90 90),(R (R Z5712 u96 96) u112 112)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z2994 u90 90) u126 126),(R Z4699 u112 112),(R (R Z5835 u103 103) u126 126)⟩,⟨(R (R Z1975 u70 70) u110 110),Z3534,(R (R Z5452 u86 86) u126 126),(R (R Z7831 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R u109 (R u79 Z2421 79) 109),(R Z4254 u86 86),(R (R Z5620 u90 90) u112 112)⟩,⟨Z1203,Z2763,(R (R Z4522 u96 96) u103 103),(R (R Z5729 u96 96) u103 103)⟩,⟨Z1756,Z3032,(R Z5326 u86 86),(R (R Z6828 u64 64) u128 128)⟩,⟨(R u109 Z2115 109),Z3642,(R (R Z5482 u86 86) u103 103),(R u109 Z2115 109)⟩⟩,⟨⟨(R u79 Z550 79),(R u113 Z2509 113),(R Z4357 u86 86),(R (R Z5641 u90 90) u126 126)⟩,⟨(R u29 Z1260 29),Z2810,(R Z4549 u96 96),(R (R (R Z5745 u96 96) u112 112) u126 126)⟩,⟨(R Z1840 u40 40),(R (R Z3180 u30 30) u64 64),(R Z5408 u112 112),(R (R Z7342 u64 64) u128 128)⟩,⟨Z2205,Z3722,(R (R Z5516 u90 90) u112 112),Z2205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2236,Z3758,Z5523⟩,⟨(R u28 (R u12 Z568 12) 28),(R u113 Z2521 113),(R Z4370 u90 90),(R (R Z5646 u90 90) u112 112)⟩,⟨Z1327,Z2831,Z4564,(R (R Z5750 u96 96) u126 126)⟩,⟨Z1851,(R Z3234 u64 64),(R (R Z5418 u86 86) u90 90),(R Z7570 u40 40)⟩⟩,⟨⟨(R u65 Z65 65),Z2276,Z3813,(R (R Z5564 u103 103) u126 126)⟩,⟨Z958,(R u49 Z2587 49),(R (R Z4438 u90 90) u103 103),(R Z5662 u96 96)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z2946,Z4663,Z5815⟩,⟨(R Z1920 u103 103),Z3395,(R (R Z5437 u86 86) u90 90),(R (R (R Z7747 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z250 8),(R u45 Z2332 45),Z3868,(R (R (R Z5600 u90 90) u96 96) u103 103)⟩,⟨(R Z1117 u30 30),(R u113 Z2719 113),Z4491,(R (R Z5717 u96 96) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3006,Z4710,Z5989⟩,⟨(R Z2001 u40 40),Z3551,(R (R Z5457 u86 86) u96 96),(R Z2001 u40 40)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4294 u112 112),(R (R Z5625 u90 90) u103 103)⟩,⟨(R u8 Z1213 8),Z2787,(R (R Z4534 u96 96) u112 112),(R Z5734 u96 96)⟩,⟨Z1789,Z3044,(R (R Z5350 u90 90) u126 126),(R (R (R Z6981 u64 64) u70 70) u128 128)⟩,⟨Z2157,Z3677,(R Z5496 u86 86),Z2157⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2242,Z3762,(R Z5533 u96 96)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u49 Z2525 49),Z4399,(R (R Z5650 u90 90) u126 126)⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),(R Z2839 u103 103),(R Z4623 u103 103),(R Z5784 u126 126)⟩,⟨Z1859,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z5425 u86 86),(R Z7644 u40 40)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z2293 u76 76) u112 112),Z3827,(R Z5580 u112 112)⟩,⟨Z989,(R u113 Z2613 113),(R (R Z4451 u90 90) u112 112),(R Z5698 u112 112)⟩,⟨(R (R u29 Z1483 29) u30 30),Z2959,Z4672,(R Z5822 u103 103)⟩,⟨(R Z1946 u40 40),Z3489,(R (R (R Z5441 u86 86) u90 90) u126 126),(R (R Z7781 u64 64) u128 128)⟩⟩,⟨⟨Z300,(R u45 Z2383 45),Z3877,(R (R Z5604 u90 90) u96 96)⟩,⟨Z1181,Z2748,(R Z4514 u96 96),(R Z5722 u96 96)⟩,⟨Z1712,Z3017,(R Z4731 u126 126),Z6533⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z3615,(R (R Z5461 u86 86) u96 96),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩⟩,⟨⟨(R u12 Z462 12),(R u49 Z2497 49),(R (R Z4320 u86 86) u90 90),(R (R (R Z5630 u90 90) u103 103) u126 126)⟩,⟨(R u8 Z1218 8),Z2802,(R Z4539 u96 96),(R (R Z5738 u96 96) u112 112)⟩,⟨(R Z1817 u103 103),(R Z3099 u128 128),(R Z5364 u96 96),(R (R Z7117 u64 64) u128 128)⟩,⟨(R Z2183 u110 110),Z3686,(R Z5505 u86 86),(R Z2183 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u12 Z2249 12),Z3767,(R (R Z5537 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2532 49),Z4418,(R Z5654 u96 96)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z2864 u40 40) u64 64),(R Z4638 u103 103),(R Z5795 u103 103)⟩,⟨Z1864,Z3327,(R (R Z5429 u86 86) u126 126),(R Z7660 u40 40)⟩⟩,⟨⟨Z141,(R u45 Z2302 45),Z3832,(R (R Z5590 u90 90) u103 103)⟩,⟨(R Z1037 u92 92),Z2650,(R (R Z4462 u90 90) u126 126),(R (R Z5709 u96 96) u103 103)⟩,⟨(R u29 Z1564 29),Z2970,(R Z4687 u126 126),(R Z5832 u103 103)⟩,⟨(R Z1971 u110 110),Z3506,(R Z5448 u86 86),(R (R (R Z7811 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z310 8),(R u45 Z2394 45),Z3881,(R (R Z5612 u90 90) u112 112)⟩,⟨(R (R Z1196 u85 85) u95 95),Z2752,(R Z4519 u96 96),(R (R Z5726 u96 96) u103 103)⟩,⟨Z1750,Z3029,(R Z5321 u86 86),(R Z6601 u40 40)⟩,⟨(R u45 Z2084 45),Z3620,(R Z5478 u86 86),(R u45 Z2084 45)⟩⟩,⟨⟨Z512,(R u113 Z2506 113),(R (R Z4328 u86 86) u96 96),(R Z5637 u90 90)⟩,⟨Z1234,Z2806,(R (R Z4546 u96 96) u126 126),(R Z5742 u96 96)⟩,⟨Z1827,(R (R Z3104 u92 92) u128 128),(R (R Z5368 u96 96) u112 112),(R (R (R Z7237 u64 64) u74 74) u128 128)⟩,⟨(R (R Z2188 u74 74) u110 110),Z3710,(R Z5509 u90 90),(R (R Z2188 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u12 Z2260 12),Z3793,(R Z5541 u96 96)⟩,⟨Z907,(R u49 Z2576 49),(R (R Z4427 u90 90) u96 96),(R (R Z5658 u96 96) u112 112)⟩,⟨(R u28 Z1426 28),(R Z2888 u128 128),(R Z4648 u103 103),Z5806⟩,⟨Z1871,Z3339,(R (R Z5433 u86 86) u90 90),(R (R Z7681 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R u109 Z2322 109),Z3853,(R (R Z5596 u90 90) u126 126)⟩,⟨Z1105,Z2672,(R Z4467 u90 90),(R Z5713 u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z2995 u90 90) u126 126),(R (R Z4702 u112 112) u126 126),(R (R Z5837 u103 103) u126 126)⟩,⟨(R (R Z1976 u70 70) u110 110),Z3536,(R Z5453 u86 86),(R (R Z1976 u70 70) u110 110)⟩⟩,⟨⟨(R u8 Z354 8),(R u109 (R u79 Z2424 79) 109),(R Z4262 u90 90),(R Z5621 u90 90)⟩,⟨(R u8 Z1204 8),Z2772,(R (R Z4523 u96 96) u103 103),(R (R (R Z5730 u96 96) u103 103) u126 126)⟩,⟨Z1762,Z3034,(R (R Z5341 u90 90) u96 96),(R (R Z6847 u64 64) u128 128)⟩,⟨Z2136,Z3649,(R (R (R Z5483 u86 86) u103 103) u112 112),Z2136⟩⟩,⟨⟨(R u79 Z555 79),(R u113 Z2511 113),(R Z4358 u86 86),(R Z5642 u90 90)⟩,⟨(R u28 Z1311 28),Z2815,(R Z4550 u96 96),(R (R Z5746 u96 96) u112 112)⟩,⟨(R Z1843 u40 40),(R (R Z3181 u30 30) u64 64),(R Z5409 u112 112),(R (R (R Z7376 u40 40) u64 64) u128 128)⟩,⟨Z2210,Z3733,(R Z5518 u90 90),Z2210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2237,Z3759,Z5526⟩,⟨(R u28 (R u12 Z585 12) 28),Z2522,(R Z4377 u96 96),(R Z5647 u90 90)⟩,⟨(R u28 Z1370 28),(R Z2836 u103 103),Z4567,(R Z5751 u96 96)⟩,⟨Z1853,(R Z3235 u64 64),(R Z5419 u86 86),Z7572⟩⟩,⟨⟨(R u65 Z71 65),Z2282,Z3820,(R Z5565 u103 103)⟩,⟨Z960,(R u49 Z2589 49),(R Z4443 u90 90),Z5677⟩,⟨(R u28 (R u12 Z1433 12) 28),Z2952,Z4664,(R Z5816 u126 126)⟩,⟨Z1924,Z3399,(R (R (R Z5438 u86 86) u90 90) u112 112),(R (R Z7753 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z259 8),(R u45 Z2335 45),Z3874,(R (R Z5601 u90 90) u96 96)⟩,⟨(R Z1119 u30 30),Z2734,Z4499,(R Z5718 u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3011,(R Z4723 u126 126),Z5993⟩,⟨(R Z2002 u40 40),Z3591,(R (R Z5458 u86 86) u96 96),(R Z2002 u40 40)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z4306 u126 126),(R (R (R Z5627 u90 90) u103 103) u112 112)⟩,⟨(R u8 Z1215 8),Z2795,(R (R Z4535 u96 96) u112 112),(R Z5735 u96 96)⟩,⟨(R Z1813 u103 103),Z3052,(R Z5351 u90 90),(R (R (R (R Z7015 u40 40) u64 64) u70 70) u128 128)⟩,⟨Z2158,Z3679,(R Z5498 u86 86),Z2158⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2243,Z3763,(R (R Z5534 u96 96) u103 103)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u49 Z2526 49),(R Z4402 u112 112),(R Z5651 u90 90)⟩,⟨(R (R Z1410 u89 89) u92 92),Z2840,(R Z4627 u103 103),(R Z5790 u103 103)⟩,⟨Z1860,(R (R Z3263 u95 95) u125 125),(R (R Z5426 u86 86) u112 112),(R (R Z7651 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z118 65),(R u45 Z2297 45),Z3829,(R Z5584 u126 126)⟩,⟨(R u28 Z991 28),(R u113 Z2615 113),(R (R Z4452 u90 90) u112 112),Z5704⟩,⟨(R u29 Z1554 29),Z2962,(R Z4675 u112 112),(R (R Z5826 u103 103) u126 126)⟩,⟨(R Z1948 u40 40),Z3496,(R (R Z5442 u86 86) u90 90),(R Z7797 u40 40)⟩⟩,⟨⟨(R u8 Z304 8),(R u45 Z2384 45),Z3878,(R (R Z5605 u90 90) u96 96)⟩,⟨Z1184,Z2749,(R Z4515 u96 96),(R (R Z5723 u96 96) u126 126)⟩,⟨Z1735,Z3018,(R (R Z5314 u86 86) u90 90),Z6541⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z3617,(R (R (R Z5462 u86 86) u96 96) u126 126),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩⟩,⟨⟨(R u12 Z463 12),(R u49 Z2500 49),(R (R Z4325 u86 86) u96 96),(R (R Z5631 u90 90) u103 103)⟩,⟨(R u8 Z1220 8),Z2803,(R Z4540 u96 96),(R Z5739 u96 96)⟩,⟨Z1818,(R (R Z3100 u92 92) u128 128),(R (R Z5365 u96 96) u103 103),(R (R (R Z7151 u40 40) u64 64) u128 128)⟩,⟨(R (R Z2184 u74 74) u110 110),Z3688,(R (R Z5506 u86 86) u126 126),(R (R Z2184 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2254,Z3769,(R Z5538 u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2555 113),(R Z4422 u90 90),(R (R Z5655 u96 96) u103 103)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z2865 u40 40) u64 64),(R (R Z4642 u103 103) u126 126),(R Z5800 u126 126)⟩,⟨Z1865,Z3328,(R Z5430 u86 86),(R (R (R Z7666 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R u45 Z2303 45),Z3842,(R (R Z5593 u90 90) u112 112)⟩,⟨(R Z1039 u92 92),Z2652,(R (R Z4463 u90 90) u126 126),(R Z5710 u96 96)⟩,⟨(R u29 Z1566 29),Z2975,Z4691,(R (R Z5833 u103 103) u126 126)⟩,⟨(R (R Z1972 u70 70) u110 110),Z3528,(R (R Z5449 u86 86) u112 112),(R (R (R Z7817 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R Z326 u15 15),(R u45 Z2396 45),Z3884,(R Z5613 u90 90)⟩,⟨(R Z1199 u95 95),Z2754,(R Z4520 u96 96),(R (R (R Z5727 u96 96) u103 103) u112 112)⟩,⟨Z1752,Z3030,(R (R Z5322 u86 86) u112 112),(R (R (R Z6625 u40 40) u64 64) u128 128)⟩,⟨(R u45 Z2096 45),Z3633,(R (R Z5479 u86 86) u126 126),(R u45 Z2096 45)⟩⟩,⟨⟨(R u12 Z516 12),(R u113 Z2507 113),(R (R Z4350 u86 86) u112 112),(R (R Z5638 u90 90) u112 112)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z2807,(R (R Z4547 u96 96) u126 126),(R (R Z5743 u96 96) u112 112)⟩,⟨Z1832,(R u45 (R u29 Z3115 29) 45),(R (R Z5371 u96 96) u126 126),(R (R (R (R Z7271 u40 40) u64 64) u74 74) u128 128)⟩,⟨Z2189,Z3716,(R (R Z5510 u90 90) u96 96),Z2189⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u12 Z2261 12),Z3794,Z5552⟩,⟨(R (R Z931 u86 86) u90 90),(R u49 Z2577 49),(R Z4431 u90 90),(R Z5659 u96 96)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z2889,(R Z4655 u112 112),(R Z5807 u112 112)⟩,⟨(R u45 Z1873 45),Z3373,(R (R Z5434 u86 86) u90 90),(R (R Z7684 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3854,(R Z5597 u90 90)⟩,⟨Z1111,Z2673,(R Z4468 u90 90),(R Z5714 u96 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z2998 u90 90) u126 126),(R (R Z4703 u112 112) u126 126),(R Z5843 u112 112)⟩,⟨Z1989,Z3540,(R (R Z5454 u86 86) u96 96),Z1989⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z2456 u40 40) u64 64),(R Z4269 u96 96),(R Z5622 u90 90)⟩,⟨Z1205,(R (R Z2782 u86 86) u126 126),(R Z4527 u96 96),(R (R Z5731 u96 96) u103 103)⟩,⟨Z1765,Z3035,(R Z5343 u90 90),(R (R Z6855 u64 64) u128 128)⟩,⟨Z2145,Z3656,(R (R Z5484 u86 86) u103 103),Z2145⟩⟩,⟨⟨(R u79 Z557 79),(R u113 Z2514 113),(R (R Z4362 u86 86) u126 126),(R (R Z5643 u90 90) u112 112)⟩,⟨Z1317,Z2818,(R Z4551 u96 96),(R Z5747 u96 96)⟩,⟨Z1845,(R (R Z3182 u30 30) u64 64),(R (R Z5410 u112 112) u126 126),(R (R Z7511 u64 64) u128 128)⟩,⟨Z2211,Z3735,(R (R Z5519 u90 90) u126 126),Z2211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2238,Z3760,(R Z5530 u126 126)⟩,⟨(R (R u12 Z587 12) u16 16),(R u49 Z2523 49),(R Z4378 u96 96),(R (R Z5648 u90 90) u126 126)⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),(R Z2837 u103 103),Z4578,(R (R Z5752 u96 96) u126 126)⟩,⟨Z1854,(R (R Z3258 u125 125) u128 128),(R (R Z5420 u86 86) u96 96),(R (R Z7577 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z2290 u76 76) u112 112),Z3821,Z5574⟩,⟨Z967,(R u49 Z2591 49),(R Z4447 u90 90),(R (R Z5682 u103 103) u112 112)⟩,⟨(R u29 Z1474 29),Z2953,(R Z4668 u126 126),(R Z5817 u103 103)⟩,⟨Z1943,Z3401,(R (R Z5439 u86 86) u90 90),(R (R Z7762 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z263 8),(R u45 Z2337 45),Z3875,(R (R Z5602 u90 90) u96 96)⟩,⟨Z1148,Z2742,Z4511,(R Z5719 u96 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3012,Z4727,Z6001⟩,⟨Z2003,Z3613,(R (R (R Z5459 u86 86) u96 96) u112 112),Z2003⟩⟩,⟨⟨Z429,(R (R (R Z2461 u16 16) u40 40) u64 64),Z4310,(R (R Z5628 u90 90) u103 103)⟩,⟨Z1216,Z2797,(R (R Z4536 u96 96) u112 112),(R (R Z5736 u96 96) u126 126)⟩,⟨(R Z1814 u103 103),Z3054,(R Z5358 u112 112),(R (R (R Z7030 u64 64) u70 70) u128 128)⟩,⟨Z2159,Z3680,(R (R Z5499 u86 86) u112 112),Z2159⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u12 Z2246 12),Z3764,(R Z5535 u96 96)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R u49 Z2527 49),Z4410,(R (R Z5652 u90 90) u126 126)⟩,⟨(R u28 Z1414 28),Z2841,(R (R Z4630 u103 103) u112 112),(R Z5793 u103 103)⟩,⟨Z1862,Z3318,(R Z5427 u86 86),(R Z7652 u40 40)⟩⟩,⟨⟨(R u65 Z127 65),(R u45 Z2298 45),Z3830,(R (R Z5587 u90 90) u96 96)⟩,⟨Z1027,Z2628,(R Z4454 u90 90),(R Z5707 u126 126)⟩,⟨(R u29 Z1555 29),Z2964,Z4679,(R Z5827 u103 103)⟩,⟨Z1951,Z3500,(R (R Z5443 u86 86) u96 96),(R (R (R Z7802 u40 40) u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z306 8),(R u45 Z2385 45),Z3879,(R (R (R Z5606 u90 90) u96 96) u126 126)⟩,⟨Z1193,Z2750,(R Z4516 u96 96),(R Z5724 u96 96)⟩,⟨Z1736,Z3023,(R Z5315 u86 86),Z6543⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z3618,(R (R Z5463 u86 86) u96 96),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩⟩,⟨⟨(R u12 Z474 12),(R u49 Z2502 49),(R (R Z4326 u86 86) u96 96),(R Z5634 u90 90)⟩,⟨(R u8 Z1221 8),Z2804,(R Z4542 u96 96),(R Z5740 u96 96)⟩,⟨Z1820,(R Z3102 u92 92),(R Z5366 u96 96),(R (R Z7166 u64 64) u128 128)⟩,⟨(R (R Z2185 u74 74) u110 110),Z3707,(R Z5507 u86 86),(R (R Z2185 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u12 Z2255 12),Z3773,(R Z5539 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2557 113),(R (R Z4425 u90 90) u96 96),(R Z5656 u96 96)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z2866 u40 40) u64 64),(R (R Z4643 u103 103) u126 126),Z5804⟩,⟨Z1867,Z3331,(R (R Z5431 u86 86) u90 90),(R (R Z7672 u64 64) u128 128)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u45 Z2306 45),Z3850,(R Z5594 u90 90)⟩,⟨(R Z1040 u92 92),Z2669,(R (R Z4464 u90 90) u126 126),(R Z5711 u96 96)⟩,⟨(R u29 Z1568 29),Z2986,Z4692,(R Z5834 u103 103)⟩,⟨(R (R Z1974 u70 70) u110 110),Z3531,(R Z5451 u86 86),(R (R Z7826 u64 64) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),(R u109 Z2420 109),Z3885,(R (R Z5615 u90 90) u126 126)⟩,⟨Z1201,Z2757,(R (R Z4521 u96 96) u103 103),(R (R Z5728 u96 96) u103 103)⟩,⟨Z1755,Z3031,(R Z5324 u86 86),(R (R Z6805 u64 64) u128 128)⟩,⟨(R u109 Z2110 109),Z3641,(R Z5480 u86 86),(R u109 Z2110 109)⟩⟩,⟨⟨(R u12 Z522 12),(R u113 Z2508 113),(R Z4354 u86 86),(R Z5639 u90 90)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z2809,(R (R Z4548 u96 96) u126 126),(R (R Z5744 u96 96) u112 112)⟩,⟨Z1833,(R u45 (R u29 Z3121 29) 45),(R Z5372 u96 96),(R (R (R Z7286 u64 64) u74 74) u128 128)⟩,⟨Z2203,Z3719,(R Z5512 u90 90),Z2203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2270,Z3810,(R Z5557 u126 126)⟩,⟨(R Z932 u86 86),(R u49 Z2578 49),(R Z4433 u90 90),(R Z5660 u96 96)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R Z2892 u128 128),Z4659,Z5813⟩,⟨(R u109 Z1905 109),Z3384,(R (R (R Z5435 u86 86) u90 90) u103 103),(R (R Z7686 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R u45 Z2330 45),Z3861,(R (R Z5598 u90 90) u96 96)⟩,⟨Z1114,Z2674,(R Z4469 u96 96),(R (R Z5715 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2999,(R Z4706 u112 112),(R (R Z5864 u112 112) u126 126)⟩,⟨(R Z1998 u40 40),Z3542,(R (R Z5455 u86 86) u96 96),(R Z1998 u40 40)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z2457 u16 16) u40 40),(R Z4270 u96 96),(R (R Z5623 u90 90) u126 126)⟩,⟨(R u8 Z1209 8),(R (R Z2784 u86 86) u126 126),(R Z4528 u96 96),(R Z5732 u96 96)⟩,⟨Z1770,Z3038,(R (R Z5347 u90 90) u112 112),(R (R Z6868 u64 64) u128 128)⟩,⟨Z2151,Z3672,(R (R Z5485 u86 86) u103 103),Z2151⟩⟩,⟨⟨(R Z562 u76 76),(R u113 Z2517 113),(R Z4365 u86 86),(R (R Z5644 u90 90) u112 112)⟩,⟨(R u28 Z1321 28),Z2822,(R Z4552 u96 96),(R (R Z5748 u96 96) u126 126)⟩,⟨Z1846,Z3211,(R Z5411 u112 112),(R (R (R Z7545 u40 40) u64 64) u128 128)⟩,⟨Z2212,Z3737,(R Z5520 u90 90),Z2212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12589 ok12589)
