import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s38661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 90169885884436) (lf 57349)) (node (lf 10478164980977407000588) (lf 819749701120606252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 6641539521041959993372) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130481580922486792) (lf 6376054815) (lf 6376054815))) (node (node (lf 1122313) (lf 3547567) (lf 11812519974) (lf 1122313)) (node (lf 11879637157) (lf 1144014371850010678) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151792) (lf 94568603549726) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 16845832248) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3449251) (lf 8707908128071660404772) (lf 10671480971)) (node (lf 11142112669538808283150) (lf 7822104113566684741648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730827) (lf 8264961094718503436332) (lf 16040730827) (lf 16040730827)) (node (lf 7449976937) (lf 1130537660042870852) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957885309074) (lf 963877532842246168) (lf 1153035866970128452) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 6420169582758764707864) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650899) (lf 9371810779537410097204) (lf 16577650899) (lf 16577650899)) (node (lf 17248985321) (lf 7305658325498614562824) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1204363) (lf 3473695) (lf 1153035863748902932) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 878300895061114926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 7895981168451274506268) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 1130538755527983112) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13490069641) (lf 3277139) (lf 15973351534) (lf 13490069641)) (node (lf 1044936280432230564) (lf 1144019869408149568) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377182341) (lf 8264952079822667284510) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 16846323828) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250834952) (lf 3539327) (lf 8707908129171172032550) (lf 1225023080250834952)) (node (lf 8781505959233624260750) (lf 86871082516496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 8265096202707324796972) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16309182643) (lf 1130533262801600592) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546404981246148614) (lf 819744752848519196) (lf 8781713156148537688168) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 9371657641756916432920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761481) (lf 7896071254737473241142) (lf 1761481) (lf 1761481)) (node (lf 208914457788476) (lf 1153029265873731592) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 7305658333195195957270) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 1144009973803499566) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 9371756723147742019612) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 16845537300) (lf 1892581) (lf 1892581))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 129755526299716) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 15033172003) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 7896107270340352737310) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 963849490866397200) (lf 140753059053672) (lf 1543675923)) (node (lf 12148170899) (lf 7822203192758487072784) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9371765740242601426990) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 76974940848136) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 774706000279396382) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 7895990173451506008088) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 9371909859828724056118) (lf 778323) (lf 778323)) (node (lf 9408965512754617893054) (lf 91268860657676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 8781587010278994346006) (lf 1543626759)) (node (lf 30239724199943) (lf 1008905279020490804) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 9371846795140289593372) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204107) (lf 3285391) (lf 129757942218856) (lf 17043571204107)) (node (lf 130304007577765) (lf 1008923977362178134) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 7822203208151649861676) (lf 14027399367) (lf 14027399367)) (node (lf 130307833233580) (lf 1130517868027969592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801187861) (lf 810731500307120152) (lf 8560226100085774745656) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 105562780467216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832803989) (lf 8265096203806836424750) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 8559964864919107715080) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683667202056) (lf 10603749406) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 123158724870216) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 11812323342) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 108861583835156) (lf 548871)) (node (lf 103914386137229) (lf 11544059948) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056383) (lf 86871887822876) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 16845438984) (lf 15101321375) (lf 15101321375))) (node (node (lf 9739988966106397196292) (lf 3162439) (lf 114360350015526) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 12885426211) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 9371720695450234617886) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 13288128539) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3391869) (lf 140749300875302) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 6346382602065745772560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027382927) (lf 7896071249239915102252) (lf 14027382927) (lf 14027382927)) (node (lf 202317522370664) (lf 936857584546742342) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 8560226107782356140102) (lf 1237015)) (node (lf 65425170161703) (lf 7379400274593406222360) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577650887) (lf 8265042163909842763828) (lf 16577650887) (lf 16577650887)) (node (lf 2007225) (lf 140749300629512) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1597587) (lf 3195173) (lf 11812388886) (lf 1597587)) (node (lf 999903581552459926) (lf 900815593925050414) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499757) (lf 6715398554930970476572) (lf 499757) (lf 499757)) (node (lf 141302345490641) (lf 1130504670935449612) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 2885787659) (lf 3539285) (lf 107764488110136) (lf 2885787659)) (node (lf 1044936280432214152) (lf 13423370312) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670170696942895236) (lf 100066161770526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 2097179) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015049) (lf 878285499884830736) (lf 936856486444400708) (lf 97316511015049)) (node (lf 12953460911) (lf 6420241635954756255760) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 9371954890327439704108) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679221) (lf 1130534363923857512) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 10940022812) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 7084324427007554584600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 7822320307239519846454) (lf 1843413) (lf 1843413)) (node (lf 1720444884563509310) (lf 1153030365385375752) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 1062946279149895702) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 878301994975412276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 7822239228152575868956) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130512368053829652) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3539297) (lf 114362497499206) (lf 95118293049483)) (node (lf 59926403964941) (lf 17046986878) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 123155906297886) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 140754334040102) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 1099009162774216814) (lf 12013723795)) (node (lf 16308920467) (lf 7084360451406527102992) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 7896071250339426730030) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390102) (lf 6051198663690790535176) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026202252887867526) (lf 810737553727979550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 7084360455804573614104) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 116561118134336) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 127552744914956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 91270471270436) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 1144021519816441908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047702584) (lf 139648446742556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1130538756467507222) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750407) (lf 3482023) (lf 17181769832) (lf 25840603750407)) (node (lf 103915460010125) (lf 1144037461594194016) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 7084360466799689891884) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 1130537659237564472) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 878301993096364056) (lf 8707908139066776682552) (lf 99516339626131)) (node (lf 103915996881045) (lf 109960827043856) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 9371954891426951331886) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323383) (lf 11812274184) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10268893321) (lf 963859941058854942) (lf 10268893321) (lf 10268893321)) (node (lf 516157) (lf 7896107267041817853976) (lf 516157) (lf 516157)) (node (lf 761941) (lf 8265105225299742343240) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 114358739402766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 134150351650836) (lf 1138821)) (node (lf 990895282651873428) (lf 963864884028997667) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 9371657643955939688476) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 1130504670667014152) (lf 2089183) (lf 2089183))) (node (node (lf 9740205143287027277828) (lf 3375433) (lf 135251071254566) (lf 9740205143287027277828)) (node (lf 11879620745) (lf 954868685058244672) (lf 11879620745) (lf 11879620745)) (node (lf 1630403) (lf 7895990176750040891422) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 16846028880) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3506557) (lf 1153022670817132582) (lf 9346855575561)) (node (lf 131403519221903) (lf 7822122127965194256400) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 7822320301741961707564) (lf 13624729743) (lf 13624729743)) (node (lf 7986913395) (lf 1130533262130511942) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 734173611149213724) (lf 8707908146763358076998) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 9371648634557661675544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 139650057355316) (lf 135804116164759) (lf 135804116164759)) (node (lf 1908921) (lf 8560117987306438590472) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 114359276273686) (lf 1409359877)) (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 7895990175650529263644) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 10403037198) (lf 17248821457) (lf 17248821457))) (node (node (lf 13624254603) (lf 3490135) (lf 129754720993336) (lf 13624254603)) (node (lf 3154468875) (lf 1008916274136809507) (lf 3154468875) (lf 3154468875)) (node (lf 12027664485213765386246) (lf 9371765731446508404766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 1130512369127571492) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 819744752043212816) (lf 1044949474571255888) (lf 114908697043081)) (node (lf 11879686289) (lf 94567664025616) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 7896017207143898185774) (lf 14027399313) (lf 14027399313)) (node (lf 13724904574675183108148) (lf 1071986461069115419) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 963856087935901724) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 7895981166252251250712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843401) (lf 116560447045686) (lf 1843401) (lf 1843401)) (node (lf 141304358953151) (lf 8707908112678497615880) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 1153022669743390742) (lf 11074183301)) (node (lf 12148056197) (lf 900818892459933748) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 105563585773596) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130538756333289492) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3260771) (lf 135253218738246) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 1008922875703066708) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120437257) (lf 9371900839435329765406) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 138002669371472) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 878287699444989976) (lf 7305793459875714990136) (lf 29139004465171)) (node (lf 31339638579221) (lf 8264952072126085890064) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879364) (lf 7822320302841473335342) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798732086115580952630) (lf 8559955857719852957704) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 13745439023113) (lf 819741998096760862) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515703) (lf 8264952076524132401176) (lf 1515703) (lf 1515703)) (node (lf 1827027) (lf 7896161332227578953792) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 17181016076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 108862657576996) (lf 11208302727)) (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 175926223011896) (lf 8265105201110486532124) (lf 175926223011896) (lf 175926223011896)) (node (lf 6778560549) (lf 16845668388) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 3309941) (lf 17181802604) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 5829855753602429288464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399305) (lf 7896017206044386557996) (lf 14027399305) (lf 14027399305)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525703317) (lf 900803493189935128) (lf 1153051259327840312) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 123154966773776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7896026217641687826484) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 114358336749576) (lf 16577896681) (lf 16577896681))) (node (node (lf 828746454143238280) (lf 1008893184392585246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 123155503644696) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 139652204838996) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 135249460641806) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1062946279015677972) (lf 1138823)) (node (lf 10551816850382935736334) (lf 1008900885470511148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 7084324429206577840156) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1130531058946473992) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731907717) (lf 3244363) (lf 13288996934) (lf 9731907717)) (node (lf 12416589961) (lf 1008911876090232867) (lf 12416589961) (lf 12416589961)) (node (lf 55531042054213) (lf 7084360459103108497438) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986798663) (lf 15838961772) (lf 7986798663) (lf 7986798663))) (node (node (lf 1224988445433233416) (lf 3408255) (lf 8707800042780114944038) (lf 1224988445433233416)) (node (lf 8781505959783715651750) (lf 6641539514444890226704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 117659287601196) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7718199347) (lf 1130538759688732742) (lf 7718199347) (lf 7718199347))) (node (node (lf 47830836371463) (lf 878296495806578716) (lf 9076843033735778336848) (lf 47830836371463)) (node (lf 135802102669463) (lf 7379409281792660979736) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761493) (lf 9371909858729212428340) (lf 1761493) (lf 1761493)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 134150485868566) (lf 2483134469)) (node (lf 1368227) (lf 963865983540813870) (lf 1368227) (lf 1368227)) (node (lf 864795044384964764) (lf 7379508363183486566428) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 942183) (lf 1130531059349127182) (lf 942183) (lf 942183))) (node (node (lf 15944059559947) (lf 3490139) (lf 17181376568) (lf 15944059559947)) (node (lf 11611234443) (lf 14228676692) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 8265006123018195828766) (lf 14430052551) (lf 14430052551)) (node (lf 1908967) (lf 1130511269750145062) (lf 1908967) (lf 1908967))) (node (node (lf 936828446616682632) (lf 9663963152) (lf 1107999869354557520) (lf 936828446616682632)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 100067235512366) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 1130537662861443182) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145171) (lf 1008892084880957468) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616408) (lf 6715398552731947221016) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1008923978503880856) (lf 7896161326730020814902) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445881521099734106334) (lf 1153052355618258952) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1153029266813255702) (lf 1006706695)) (node (lf 125906229502117) (lf 963869287243235380) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9371810766343270563868) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130494776001740822) (lf 1990851) (lf 1990851))) (node (node (lf 774704907479523466) (lf 3211625) (lf 130855843250256) (lf 774704907479523466)) (node (lf 95119232770189) (lf 1144030862041055299) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 6641611587432091074604) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906717924) (lf 138004682637422) (lf 15906717924) (lf 15906717924))) (node (node (lf 29138736029701) (lf 774708756306296856) (lf 7674737348549831868472) (lf 29138736029701)) (node (lf 31339638464533) (lf 7822239221555506102288) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916693) (lf 117659421818926) (lf 14295916693) (lf 14295916693)) (node (lf 17114783975) (lf 6124994647185017716744) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330428896601853558792) (lf 878307491057238046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 9371765728147973521432) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 9371909865326282195008) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 82472901722126) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 130852890460196) (lf 13355835527)) (node (lf 15503646887) (lf 963870386754863158) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 6641602572536254922782) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 1441947) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938927759) (lf 3252619) (lf 17181868148) (lf 96217938927759)) (node (lf 1433647) (lf 6715299469142098378768) (lf 1433647) (lf 1433647)) (node (lf 1486246156182241290) (lf 7379517379178834346028) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 140203773452463) (lf 1044942876092203076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 13087473688) (lf 8707755023276515573828) (lf 117108525670533)) (node (lf 1499191) (lf 8265105194513416765456) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 105565196386356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001657) (lf 135249057988616) (lf 17249001657) (lf 17249001657))) (node (node (lf 1302683) (lf 783720896249823267) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 9371909843336049639448) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 8265105231896812109908) (lf 6510338135) (lf 6510338135)) (node (lf 3375377) (lf 8707908115977032499214) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 11812372500) (lf 155653)) (node (lf 10478164998020038606868) (lf 864785697394393132) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 6715326497336932417564) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1130484879457419272) (lf 8523603999) (lf 8523603999))) (node (node (lf 13745036271623) (lf 3195205) (lf 101166210285606) (lf 13745036271623)) (node (lf 11208532105) (lf 1144014369366499382) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231119024) (lf 7822194193255813709854) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 13153894427) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 3187075) (lf 828759099599945766) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 8264825971336519286800) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027415695) (lf 9371765739143089799212) (lf 14027415695) (lf 14027415695)) (node (lf 7449976913) (lf 1107993268392067099) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230218758660702340) (lf 1008889885857439768) (lf 8707908145663846449220) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 6641530511643681980440) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 109963242962996) (lf 14430134423) (lf 14430134423)) (node (lf 2105589) (lf 7674593206973476683784) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335435) (lf 3490079) (lf 8707908119275567382548) (lf 1335435)) (node (lf 105014031999119) (lf 819750800632234030) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 8264916049926136627228) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802128) (lf 140754333794312) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13490135177) (lf 3375445) (lf 16376004724) (lf 13490135177)) (node (lf 1044931881714614408) (lf 1144021520621748288) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1026937276696404162) (lf 9371756724247253647390) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 16509747227) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 95668450910254) (lf 1062950678941237304) (lf 79724190736521)) (node (lf 11879702701) (lf 7822131135164449013776) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770662473870) (lf 9371900847131911159852) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224480056519836713138) (lf 1130534362313244752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279848181766) (lf 819740898585133084) (lf 9003074085033454960744) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 6420241640352802766872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430052505) (lf 8265006136212335362102) (lf 14430052505) (lf 14430052505)) (node (lf 1711431637323710524) (lf 7674737322161552801800) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 7674593214670058078230) (lf 9463472261)) (node (lf 10773348927599370608674) (lf 1144021519413788718) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 7084369465202851627036) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997285959254020) (lf 3473761) (lf 134153572876356) (lf 9887652997285959254020)) (node (lf 1417261) (lf 15033720928) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8265042151815214858270) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 1130534359494672422) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422740499) (lf 963877532305375248) (lf 1071986465498316908) (lf 3422740499)) (node (lf 16308936883) (lf 8264925050528321617936) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 7379562416274619760686) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162423) (lf 78074452492296) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6715326495144419672198) (lf 774708756708950046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 8264925054926368129048) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 9371954895824997842998) (lf 778267) (lf 778267)) (node (lf 17249067233) (lf 11812306956) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 1153035863883120662) (lf 2617368583)) (node (lf 56628540203047) (lf 1008913530995081268) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325151) (lf 116558702215196) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130533258909286422) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 3375473) (lf 130857453863016) (lf 17043571204103)) (node (lf 103915728511117) (lf 1144031964036055126) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 7895990184446622285868) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906668716) (lf 1130531062167699512) (lf 15906668716) (lf 15906668716))) (node (node (lf 83418980840614172431630340) (lf 878300893584719896) (lf 8707800052675719594040) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 7822284257551779889168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416773) (lf 9371900848231422787630) (lf 16443416773) (lf 16443416773)) (node (lf 140204310421719) (lf 1153003977105915912) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581241) (lf 9371810764144247308312) (lf 1581241) (lf 1581241)) (node (lf 6510321749) (lf 139651399532616) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 101164599672846) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3408153) (lf 114359142055956) (lf 286739)) (node (lf 121506572181645) (lf 11543273516) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 7822131141761518780444) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 1130493675550572552) (lf 1827031) (lf 1827031))) (node (node (lf 9740205138888510980100) (lf 3211591) (lf 127554489745446) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 12886237248) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 6715398556030482104350) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 13288824902) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745353871) (lf 3416479) (lf 7231952430489609371686) (lf 11745353871)) (node (lf 97318524477583) (lf 6641530507245635469328) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845521) (lf 8265006130714777223212) (lf 16040845521) (lf 16040845521)) (node (lf 202317522370640) (lf 1130517868967493702) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 17044108140563) (lf 1144003925751349272) (lf 8707800060372300988486) (lf 17044108140563)) (node (lf 65424633159703) (lf 85772107743256) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 9371846808334429126708) (lf 14430036119) (lf 14430036119)) (node (lf 2105577) (lf 7231952413996934955016) (lf 2105577) (lf 2105577)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 101165136543766) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 900827139535339566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499741) (lf 7084333436405832597532) (lf 499741) (lf 499741)) (node (lf 15101305041) (lf 1130531059214909452) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033287691) (lf 3359063) (lf 108863999754296) (lf 5033287691)) (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 7822239229252087496734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 2097307) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 774698303698001936) (lf 1062957276011003972) (lf 114908697059465)) (node (lf 11879702673) (lf 6641602564839673528336) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 6715425586424339398702) (lf 5436416017) (lf 5436416017)) (node (lf 7852564565) (lf 1130537662458789992) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421443301511) (lf 10469531676) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 7379472332187444281368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239449) (lf 7896107283534492270646) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884026638398) (lf 8560226073697495678984) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 1071953478404653078) (lf 10000375941)) (node (lf 12148121765) (lf 864790095440904244) (lf 12148121765) (lf 12148121765)) (node (lf 4228243487) (lf 7896026204447548293148) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130533258775068692) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3162467) (lf 127556637229126) (lf 86321394720901)) (node (lf 59926403915789) (lf 17046683715) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 139648580960286) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 138001058758712) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 1144003925214478352) (lf 140753461706862) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 7379508356586416799760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390070) (lf 6789068426640514777096) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026205551489900678) (lf 810734798842003486) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 7379508360984463310872) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 117660629778496) (lf 1810635) (lf 1810635)) (node (lf 141304291655872) (lf 129751768203276) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 11812503588) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 864791194952532022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 7896161312436369653788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 140754333909014) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3178869) (lf 130857722298476) (lf 9961448974183116652550)) (node (lf 130304812884133) (lf 1144037459110920259) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 7379508371979579588652) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 1130538758749208632) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108525670547) (lf 864780748853870616) (lf 8781695115361749106744) (lf 117108525670547)) (node (lf 134702322458773) (lf 7822320286348798918672) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7084369478396991160372) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 101164197019656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416393367) (lf 963857187447791646) (lf 12416393367) (lf 12416393367)) (node (lf 499755) (lf 9371846792941266337816) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 9371954905720602493000) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 127552879132686) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 135249863294996) (lf 1204357)) (node (lf 990895282651873420) (lf 963864889196724268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 6420241642551826022428) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 1130511267736879112) (lf 1826975) (lf 1826975))) (node (node (lf 9731907719) (lf 3424585) (lf 17181229094) (lf 9731907719)) (node (lf 15637815461) (lf 954868679756505152) (lf 15637815461) (lf 15637815461)) (node (lf 1663171) (lf 8264925058224903012382) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 15570526312) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 3539325) (lf 7674728331454972461094) (lf 44531361898509)) (node (lf 131403384971407) (lf 8264843985735028801552) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 7896107278036934131756) (lf 16040681615) (lf 16040681615)) (node (lf 7852679219) (lf 1130534361642156102) (lf 7852679219) (lf 7852679219))) (node (node (lf 30238650327059) (lf 711654507528044572) (lf 1153051260267364422) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 6420178589958019465240) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 7896161325630509187124) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 8707691939896383438856) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 127553416003606) (lf 2483101701)) (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 8264925057125391384604) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 16845488142) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3359067) (lf 130854232637496) (lf 11476787339)) (node (lf 7181033515) (lf 1144024269602144328) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 7379562407478526738462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 1130533259848810532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559501) (lf 878301992559493136) (lf 1062963873080770640) (lf 114910844559501)) (node (lf 106114751766673) (lf 7822194185559232315408) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 8264952088618760306734) (lf 15101206673) (lf 15101206673)) (node (lf 16443662549) (lf 1130534364192292972) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782161559) (lf 963859940924637212) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 8264916047727113371672) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101141145) (lf 117659958689846) (lf 15101141145) (lf 15101141145)) (node (lf 141304358887615) (lf 8781713103371979554824) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 7674728322658879438870) (lf 13221666949)) (node (lf 15369412773) (lf 12080930868) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 7822284264148849655836) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 10066550806) (lf 1990891) (lf 1990891))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 17181491270) (lf 6346382602072256233604)) (node (lf 11068532865973856059404) (lf 1008922871206674499) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 138004279984232) (lf 893035) (lf 893035))) (node (node (lf 46731190509587) (lf 734173610880778264) (lf 7674728341350577111096) (lf 46731190509587)) (node (lf 64325255864371) (lf 9371756716550672252944) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544200348022960848916) (lf 8265042160611307880494) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783987) (lf 8707529810309797806088) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 878301993499017246) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 7084369463003828371480) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 8265096213702441074752) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 140749300662284) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 114360215797796) (lf 13355786375)) (node (lf 11745419399) (lf 12215148598) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 9371909845535072895004) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 11141341222) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 3342709) (lf 135255903092846) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 6346364587667236257808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 8264952087519248678956) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485231) (lf 936856480001851419) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190661) (lf 10200834072) (lf 1153052358839484472) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 139647641436176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 8264961099116549947444) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023669) (lf 127552476479496) (lf 2023669) (lf 2023669))) (node (node (lf 237595) (lf 1144003926154002462) (lf 237595) (lf 237595)) (node (lf 516123) (lf 139648178307096) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 123159664394326) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 17181032462) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 140749300727828) (lf 1204359)) (node (lf 10551960965571011592206) (lf 1008900880973979692) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 7379472334386467536924) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1130533257969762312) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10268778629) (lf 3293515) (lf 13960085584) (lf 10268778629)) (node (lf 15637881009) (lf 1008911880586788928) (lf 15637881009) (lf 15637881009)) (node (lf 11953940559313576148996) (lf 7379508364282998194206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 16846258284) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 3441023) (lf 9002947947960004640806) (lf 10035389073414974177288)) (node (lf 8781442908838841073806) (lf 6715326490739862650896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 123156845821996) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 140754334302278) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 783715955829489692) (lf 1153049061915164752) (lf 47832447049751)) (node (lf 100617327796375) (lf 86871619387416) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150809) (lf 9371954894725486215220) (lf 14430150809) (lf 14430150809)) (node (lf 208914994790492) (lf 8560172030501967134728) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 135249997512726) (lf 4630618117)) (node (lf 1400995) (lf 963877534318641198) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 98966515908636) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1130485979774369812) (lf 843843) (lf 843843))) (node (node (lf 15944059559941) (lf 3318163) (lf 108864805060676) (lf 15944059559941)) (node (lf 15772000427) (lf 14362632278) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 9371810767442782191646) (lf 15503909063) (lf 15503909063)) (node (lf 15638241481) (lf 1130512369261789222) (lf 15638241481) (lf 15638241481))) (node (node (lf 7674638247921714299016) (lf 10939924496) (lf 140751448440912) (lf 7674638247921714299016)) (node (lf 3691421747) (lf 6715398548333900709904) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 7822239238048180518958) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1103514964915290292) (lf 1130538762373087342) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488007) (lf 1008913529384468508) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405154423445291032) (lf 7379481339386699038744) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778333) (lf 8265096208204882935862) (lf 778333) (lf 778333)) (node (lf 9445881521099734106302) (lf 78074720927756) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1153030366324899862) (lf 1543577607)) (node (lf 125906229436549) (lf 963877534721294388) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 109961632350236) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1130504671606538262) (lf 1990819) (lf 1990819))) (node (node (lf 774704907278172292) (lf 3260777) (lf 134154378182736) (lf 774704907278172292)) (node (lf 130303739125925) (lf 1144030866671910996) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512069) (lf 6715398563727063498796) (lf 13490512069) (lf 13490512069)) (node (lf 130307833233580) (lf 138005219508342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 783715955561054232) (lf 8560181064089500958776) (lf 46732801155093)) (node (lf 64325255864357) (lf 8264961079325340647440) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 123156980039726) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 7231799291609604079624) (lf 17114783959) (lf 17114783959))) (node (node (lf 1261021641035644936) (lf 900806791725080606) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622745) (lf 105563317338136) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 9371954901322555981888) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 792716007318929422) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 134151425392676) (lf 11208417415)) (node (lf 100617059360903) (lf 963877534855512118) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 6715389548831227346974) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 2056368) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 3277175) (lf 17181884534) (lf 10671497359)) (node (lf 25841409253391) (lf 7084234350616960499728) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 100067101294636) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 1130531062973005892) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136348821) (lf 954852741401444376) (lf 1153030369411907652) (lf 117110136348821)) (node (lf 31339772796967) (lf 9371954874934276915216) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996332616565440534) (lf 7822284277342989189172) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023657) (lf 17180983304) (lf 2023657) (lf 2023657))) (node (node (lf 1269907) (lf 783720904101576748) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 9371954879332323426328) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 9371909876321398472788) (lf 8523620447) (lf 8523620447)) (node (lf 3408145) (lf 1153051256509267982) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 101165002326036) (lf 155655)) (node (lf 10478164998020038606860) (lf 900814494413422636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 7084261378811794538524) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130485978969063432) (lf 1843423) (lf 1843423))) (node (node (lf 40133315338247) (lf 3260741) (lf 107763280150566) (lf 40133315338247)) (node (lf 15637733541) (lf 1144021519950659638) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620096901296) (lf 7895981169550786134046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 13154607172) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3219847) (lf 1062946280223637542) (lf 96217938911367)) (node (lf 11142328842320922066958) (lf 9371630615761105649680) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14966988999) (lf 105564659515436) (lf 14966988999) (lf 14966988999)) (node (lf 7449944145) (lf 1130538759554515012) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822230220957683957892) (lf 1008895936929988632) (lf 8781713136357328388164) (lf 7822230220957683957892)) (node (lf 65424633258023) (lf 6715317487938654404632) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038151) (lf 7822320306140008218676) (lf 14967038151) (lf 14967038151)) (node (lf 17248985273) (lf 8707610875103090622472) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1597579) (lf 3522847) (lf 90170020102166) (lf 1597579)) (node (lf 855771350710796430) (lf 878301994572759086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499765) (lf 9371720694350722990108) (lf 499765) (lf 499765)) (node (lf 15101321425) (lf 10403020812) (lf 15101321425) (lf 15101321425))) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 16510222454) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 13422362659) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 954873085387358340) (lf 7084369466302363254814) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 16510050422) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 684626310546522128) (lf 1107986675215024184) (lf 97316511015053)) (node (lf 106114751783085) (lf 8264852992934283558928) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 8265105209906579554348) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1130537660848177232) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 864780749122306076) (lf 1153051262549065832) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 6641602569237720039448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761433) (lf 9371810780636921724982) (lf 1761433) (lf 1761433)) (node (lf 2089087) (lf 8560181037701221892104) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 828759098526203926) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 819754099167117364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 7379517370382741323804) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 3490145) (lf 135253084520516) (lf 86321394720907)) (node (lf 24741897609229) (lf 15033172035) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 116558836432926) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1130537658029604902) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 1099008063262589036) (lf 10134659219)) (node (lf 12282388627) (lf 9371729694952907980816) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 105564793733166) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 8707502788712033533960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7895918115861830975622) (lf 783715955963707422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 9371729699350954491928) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765570287955020955674) (lf 109964048269376) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249067201) (lf 101164465455116) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764852231) (lf 3309881) (lf 8707908120375079010326) (lf 4764852231)) (node (lf 56628003266567) (lf 1144013272338382900) (lf 56628003266567) (lf 56628003266567)) (node (lf 1581121) (lf 117658213859356) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130534358420930582) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3408241) (lf 134155988795496) (lf 25840603766799)) (node (lf 130304812916909) (lf 1144031966183538774) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 8264925065921484406828) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1130533261190987832) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 819744752580083736) (lf 8781587028970692018232) (lf 86321931657363)) (node (lf 99517816152213) (lf 8265006115321614434320) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 8265105211006091182126) (lf 14295802005) (lf 14295802005)) (node (lf 140204310421687) (lf 90169080578056) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101715094462613) (lf 954852741804097566) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 109961363914776) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 8265096218100487585864) (lf 794717) (lf 794717)) (node (lf 3482023) (lf 107761669537806) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 127553281785876) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 13087637548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 7895918118056491204636) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1130494775062216712) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205143286557491204) (lf 3293511) (lf 129753513033766) (lf 9740205143286557491204)) (node (lf 15637733513) (lf 12885450816) (lf 15637733513) (lf 15637733513)) (node (lf 680003) (lf 95668115193886) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 16845946950) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 7674674288259443916838) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 7084252365015470014480) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730767) (lf 9371810775139363586092) (lf 16040730767) (lf 16040730767)) (node (lf 202317522337872) (lf 1044943975603830854) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 30238650343447) (lf 1143997876692082712) (lf 9076734941847163109446) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 7895909108658213191704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650839) (lf 117659824472116) (lf 16577650839) (lf 16577650839)) (node (lf 17248886969) (lf 7305739390291907379208) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1089541) (lf 3260709) (lf 107762206408726) (lf 1089541)) (node (lf 8191210140077751713934) (lf 11677319203) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 95667980976156) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 1130533258238197772) (lf 17248821469) (lf 17248821469))) (node (node (lf 9597722763) (lf 3408215) (lf 114361557975096) (lf 9597722763)) (node (lf 3154485291) (lf 963880277192015939) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 7896026205547059920926) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 2097403) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 140750643134532) (lf 114910844559503)) (node (lf 106114751783057) (lf 6715389541134645952528) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223377) (lf 7084360467899201519662) (lf 6510223377) (lf 6510223377)) (node (lf 7852564533) (lf 1130538761970434152) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985504407) (lf 13087506460) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 94568200896536) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 8265042165009354391606) (lf 1745097) (lf 1745097)) (node (lf 14093884494345342271550) (lf 8707800026287440527368) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 1107982275423682582) (lf 11074117765)) (node (lf 11611185285) (lf 864790088998453300) (lf 11611185285) (lf 11611185285)) (node (lf 8523341871) (lf 8264961085922410414108) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1130534358286712852) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3195235) (lf 129755660517446) (lf 95117487743109)) (node (lf 11068316684945203691532) (lf 17047249022) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259986953) (lf 7896161313535881281566) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 138001864065092) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 734172511369134104) (lf 140753864360052) (lf 7748434236364146507923)) (node (lf 1482805) (lf 98965710602256) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 9371810776238875213870) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798732086116386258998) (lf 7231790284410349322248) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026205551422750854) (lf 878300893987373086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 98966247473176) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 123158187999296) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 134149814779916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 101166076067876) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 864791188510081078) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028284) (lf 8265096193911231774748) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 11006148635) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3195253) (lf 134156257230956) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 1144037463741677664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 98967589650476) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 891820483057057819) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657349) (lf 864774695835664408) (lf 1153049060304551992) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 116557896908816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 7379517383576880857140) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 107761266884616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10268876937) (lf 963877533244899358) (lf 10268876937) (lf 10268876937)) (node (lf 499739) (lf 116558433779736) (lf 499739) (lf 499739)) (node (lf 761885) (lf 117661971955796) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 129751902421006) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 17181081620) (lf 1335429)) (node (lf 8117414155484147122316) (lf 963864884029186092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 6641602571436743295004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1130512367248523272) (lf 17114587295) (lf 17114587295))) (node (node (lf 10268778631) (lf 3457353) (lf 12349472824) (lf 10268778631)) (node (lf 12416491657) (lf 963875884313002048) (lf 12416491657) (lf 12416491657)) (node (lf 1728707) (lf 9371729702649489375262) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 16846225512) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 3359103) (lf 7674737338654227218470) (lf 44531361898505)) (node (lf 131403384938639) (lf 9371648630159615164432) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 8265042159511796252716) (lf 14966907023) (lf 14966907023)) (node (lf 7986896979) (lf 1130537660177088582) (lf 7986896979) (lf 7986896979))) (node (node (lf 47830836371475) (lf 878288799225069596) (lf 8707908152260916215888) (lf 47830836371475)) (node (lf 105015777091735) (lf 6641539518842936737816) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 8265096207105371308084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1153022668803866632) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 129752439291926) (lf 4630585349)) (node (lf 417827) (lf 954858789453594670) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 9371729701549977747484) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 1130494775464869902) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 134152767569976) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 14228414548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 105563719991326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130537657895387172) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559497) (lf 864780748316999696) (lf 1071971072335528016) (lf 114910844559497)) (node (lf 12953460881) (lf 8264916043329066860560) (lf 12953460881) (lf 12953460881)) (node (lf 123159329702032) (lf 9371756733043346669614) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 1130537662727225452) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488019) (lf 963856087936163868) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 9371720692151699734552) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843353) (lf 123157516910646) (lf 1843353) (lf 1843353)) (node (lf 140204310388959) (lf 9003074032256896827400) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221798021) (lf 3277107) (lf 8560172038198548529174) (lf 13221798021)) (node (lf 15369281669) (lf 12080144436) (lf 15369281669) (lf 15369281669)) (node (lf 12953575583) (lf 7896071240443822080028) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 10403102742) (lf 1925315) (lf 1925315))) (node (node (lf 702640716170477700) (lf 3342691) (lf 127557308317776) (lf 702640716170477700)) (node (lf 11068532865973856010252) (lf 1008922877850550356) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 9371909846634584522782) (lf 57729796874249) (lf 57729796874249)) (node (lf 893029) (lf 129754184122395) (lf 893029) (lf 893029))) (node (node (lf 29139004497941) (lf 711652308504789016) (lf 8560172056890246201400) (lf 29139004497941)) (node (lf 64324987412517) (lf 7084369458605781860368) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 9371846805035894243374) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 9002677715489687502856) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 100065759117336) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 9371900858127027437632) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 1153022669072302092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 127554355527716) (lf 10134610055)) (node (lf 15503581351) (lf 954863187500105782) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 9371954881531346681884) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443580645) (lf 16845684774) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 3162487) (lf 17181818990) (lf 96216999387271)) (node (lf 8707709974640019669132) (lf 6420151563962208682000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 9371756731943835041836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 936856485035114564) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136316053) (lf 10939990040) (lf 7674737355146901635140) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 8265096187314162008080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317907479) (lf 9371765743541136310324) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249001705) (lf 129751499767816) (lf 17249001705) (lf 17249001705))) (node (node (lf 253979) (lf 1144001175226966046) (lf 253979) (lf 253979)) (node (lf 417835) (lf 8265096191712208519192) (lf 417835) (lf 417835)) (node (lf 123160135106716) (lf 139652339056726) (lf 123160135106716) (lf 123160135106716)) (node (lf 3244301) (lf 140749300678670) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8707691946493453205524) (lf 1335431)) (node (lf 10551960982613777399830) (lf 1144008874291871788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 94568469331996) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818524) (lf 1130534357481406472) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 10268844169) (lf 3342667) (lf 15570698344) (lf 10268844169)) (node (lf 15637815433) (lf 1008911876090257472) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115941660810297348) (lf 98966650126366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 16846274670) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851340) (lf 3473791) (lf 9076734924254977064998) (lf 1225023080250851340)) (node (lf 8781505959783715651726) (lf 7084261372214724771856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 139649520484396) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577880275) (lf 1044949473161969744) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984199) (lf 878297595318222876) (lf 8781713142954398154832) (lf 47832446984199)) (node (lf 135801968418967) (lf 7895918115857467949080) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843415) (lf 105565330604086) (lf 1843415) (lf 1843415)) (node (lf 208914994790460) (lf 8707745983091911983112) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 17181098006) (lf 2483200005)) (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 7896017197248293535772) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 9932333076) (lf 942147) (lf 942147))) (node (node (lf 24740957921293) (lf 3375457) (lf 114362363281476) (lf 24740957921293)) (node (lf 11745452171) (lf 14362001475) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 109961766567966) (lf 14430036103) (lf 14430036103)) (node (lf 1908965) (lf 1130517866820010022) (lf 1908965) (lf 1908965))) (node (node (lf 936845489248256136) (lf 9664225296) (lf 1062977067220303976) (lf 936845489248256136)) (node (lf 92487031301390908245950482) (lf 7084333429808762830864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 7896026214343152943150) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 1144003926019784732) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937331224) (lf 95667712540696) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761939) (lf 9371900852629469298742) (lf 761939) (lf 761939)) (node (lf 9445881521099733975230) (lf 82472767504396) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8560226081394077073430) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1008905279020367907) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 7822320292945868685340) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130511268676403222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907479523460) (lf 3309929) (lf 135253889826896) (lf 774704907479523460)) (node (lf 103915728511141) (lf 1008923975214694486) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 7379481350381815316524) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 1130511270958104632) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465157) (lf 878297595049787416) (lf 8707755016679445807160) (lf 29139004465157)) (node (lf 64325255864341) (lf 9371765723749927010320) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 139649654702126) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 7305586267904576503816) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261038683667218452) (lf 900827138461597726) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515701) (lf 7822284261949826400280) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 116561655005256) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 90169483231246) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 135250937036836) (lf 13355901063)) (node (lf 127005875364007) (lf 1008906383028650038) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602264933595545776) (lf 7084324430306089467934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 12348489755) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3309943) (lf 140749300858916) (lf 11745239183)) (node (lf 61026049810471) (lf 7379382255796850196496) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 7822239236948668891180) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 1130533261996294212) (lf 17114718383) (lf 17114718383))) (node (node (lf 6641530511650192507012) (lf 954846689523949592) (lf 8560226106682844512324) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 5829873772398985314328) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 7896071253637961613364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577798329) (lf 8707601867903835865096) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269899) (lf 810742494416699427) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 6346391615862070296604) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 9371954912317672259668) (lf 6510338079) (lf 6510338079)) (node (lf 3440913) (lf 1153052356020912142) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 107762072190996) (lf 286727)) (node (lf 85837127663780156267462668) (lf 11543085091) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 7379409283991684235292) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 10402988040) (lf 17114603743) (lf 17114603743))) (node (node (lf 40133852274697) (lf 3293509) (lf 108862791794726) (lf 40133852274697)) (node (lf 12416589991) (lf 900827140743299136) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 16845930564) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480967) (lf 3375485) (lf 1107982276497424422) (lf 10671480967)) (node (lf 11142328850567594852366) (lf 5829873768000938803216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040730823) (lf 7822284272944942678060) (lf 16040730823) (lf 16040730823)) (node (lf 7315726417) (lf 140754334285892) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230220957885309060) (lf 1008889885857701912) (lf 1153051260133146692) (lf 7822230220957885309060)) (node (lf 65424633258007) (lf 7084252369413516525592) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038103) (lf 7896107282434980642868) (lf 14967038103) (lf 14967038103)) (node (lf 2007273) (lf 1062946278210371592) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1335443) (lf 3178789) (lf 91269531746326) (lf 1335443)) (node (lf 999886538786652302) (lf 864786796906020910) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 6641611578635998052380) (lf 4094009373) (lf 4094009373)) (node (lf 17248821471) (lf 1130494775330652172) (lf 17248821471) (lf 17248821471))) (node (node (lf 1006739467) (lf 3424597) (lf 2097328) (lf 1006739467)) (node (lf 1044936280432230536) (lf 13422362691) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1026930679425286276) (lf 7379517371482252951582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 16846340214) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059469) (lf 684626312694005776) (lf 140749837828152) (lf 114908697059469)) (node (lf 97318524526737) (lf 9371657637358869921808) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223433) (lf 9371909854331165917228) (lf 6510223433) (lf 6510223433)) (node (lf 7852679253) (lf 1130533264412213352) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615582834835) (lf 900827138327379996) (lf 1153052362329145452) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 6715389545532692463640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101239497) (lf 109963377180726) (lf 15101239497) (lf 15101239497)) (node (lf 1720444884563640382) (lf 8707754990291166740488) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 936845489583292438) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 819754092724666420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 100066027552796) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1130504671472320532) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3514795) (lf 17181474884) (lf 95117487743115)) (node (lf 59926403964965) (lf 15033983072) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 117658348077086) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1130538757541249062) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 1008885487811190800) (lf 140753327489132) (lf 14161191059)) (node (lf 16308953267) (lf 6715425569931664982032) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 7822284274044454305838) (lf 16309182611) (lf 16309182611)) (node (lf 65427854778423) (lf 81372987424776) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7896026205551489900690) (lf 878297595452440606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 6715425574329711493144) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 8265042170506912530496) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 114358605185036) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617434119) (lf 3326265) (lf 1153049058022850582) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 1144013269854871604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702584) (lf 123155772080156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130537656955863062) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3457393) (lf 135255500439656) (lf 25840603750411)) (node (lf 130304007577741) (lf 1144037459110920227) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 9371729710346070769708) (lf 13490512009) (lf 13490512009)) (node (lf 8523735147) (lf 1130534360702631992) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190675) (lf 819738699561877528) (lf 1153035866164822072) (lf 99516071190675)) (node (lf 101716973625493) (lf 9371810759746200797200) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 9371909855430677545006) (lf 16443416725) (lf 16443416725)) (node (lf 140204310323415) (lf 91268592222216) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10268893333) (lf 954849988058832926) (lf 10268893333) (lf 10268893333)) (node (lf 1515673) (lf 7822320290746845429784) (lf 1515673) (lf 1515673)) (node (lf 6510321693) (lf 9371900862525073948744) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 108861181181966) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 129752305074196) (lf 1106053)) (node (lf 990878240020267148) (lf 954857684640227372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 8264852999531353325596) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 138000521560072) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205143287027277830) (lf 3342663) (lf 130853024677926) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 13087801408) (lf 12416589989) (lf 12416589989)) (node (lf 1614019) (lf 7822203200455068467230) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 13959913552) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3473789) (lf 8560118003799113007142) (lf 1187857)) (node (lf 131404458762415) (lf 85771570872336) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040681671) (lf 109962706092076) (lf 16040681671) (lf 16040681671)) (node (lf 202317388120144) (lf 1130531063107223622) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47830836387863) (lf 1144021517937393688) (lf 1153035867104346182) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 8264843990133075312664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 123157382692916) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105529) (lf 7674674271766769500168) (lf 2105529) (lf 2105529)))) (node (node (node (lf 872488965) (lf 3309861) (lf 108861718052886) (lf 872488965)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 7822203199355556839452) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 1130538755796418572) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 3424599) (lf 127555697705016) (lf 11476770955)) (node (lf 7181017131) (lf 963880284506996808) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504451858498) (lf 8264961087021922041886) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 1130504672546062372) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 810737552788455440) (lf 936857585956028486) (lf 97316510998665)) (node (lf 12953460909) (lf 7084324422609508073488) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 98967723868206) (lf 15101206729) (lf 15101206729)) (node (lf 7852433461) (lf 140754334580840) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 954852741669879836) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 7822194189957278826520) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745049) (lf 9371846809433940754486) (lf 1745049) (lf 1745049)) (node (lf 141304358953199) (lf 1153035862943596552) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 140749300744214) (lf 13221601413)) (node (lf 15369347237) (lf 878307492533633076) (lf 15369347237) (lf 15369347237)) (node (lf 8523341855) (lf 9371765730346996776988) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1130537656821645332) (lf 1892547) (lf 1892547))) (node (node (lf 95118293082253) (lf 3228003) (lf 134153707094086) (lf 95118293082253)) (node (lf 11068532865973856059428) (lf 963886879429279828) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 138001998282822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 702645109250031640) (lf 140753998577782) (lf 1220629)) (node (lf 31339638579237) (lf 7822230214356251344912) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 109962840309806) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 7305577260705321746440) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1253401) (lf 819744752982736926) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7896017195049270280216) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 139650862661696) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 135249326424076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 107763145932836) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028280) (lf 9371900838335818137628) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564517) (lf 11007123492) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 3277173) (lf 135255768875116) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 5756068777307456864272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 7822230229749414133804) (lf 13490495625) (lf 13490495625)) (node (lf 8523735087) (lf 891820488761327684) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339658901) (lf 878307490654584856) (lf 8781713129760258621496) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 117657408552976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 100067638165556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 108860778528776) (lf 17249001717) (lf 17249001717))) (node (node (lf 12416393353) (lf 1008895937332641822) (lf 12416393353) (lf 12416393353)) (node (lf 516147) (lf 117657945423896) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 123159530176596) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 130851414065166) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7674593213570546450452) (lf 1597573)) (node (lf 1302559) (lf 1008900880973791267) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 6715389547731715719196) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1130517864806744072) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3539273) (lf 13154779204) (lf 84122371432581)) (node (lf 15637717129) (lf 963875879145463872) (lf 15637717129) (lf 15637717129)) (node (lf 1613893) (lf 6715425577628246376478) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 15838576667) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3383707) (lf 8560226090190170095654) (lf 44531361882121)) (node (lf 7010555477762724118670) (lf 6346391609265000529936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 116559775957036) (lf 16040648847) (lf 16040648847)) (node (lf 7986896947) (lf 1107994367903711259) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238650327047) (lf 774708756574732316) (lf 9003056057440805912656) (lf 30238650327047)) (node (lf 101717107859607) (lf 7084261376612771282968) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 8265105214304626065460) (lf 15101255893) (lf 15101255893)) (node (lf 2056435) (lf 7305793433487435923464) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 130851950936086) (lf 1409392645)) (node (lf 1351843) (lf 963865988708352046) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 7084360458003596869660) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 1130517865209397262) (lf 827459) (lf 827459))) (node (node (lf 1155085) (lf 3440987) (lf 135252279214136) (lf 1155085)) (node (lf 11745468587) (lf 14227767363) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 7896071241543333707806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621353597059760200) (lf 1130504672680280102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 792713258540826760) (lf 900827137522073616) (lf 1098992670099800144) (lf 792713258540826760)) (node (lf 864788446912544912) (lf 9371720687753653223440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 7379517380278345973806) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 140754334613612) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532435) (lf 1008895937198424092) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937331252) (lf 6641611576436974796824) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1646745) (lf 139650191573046) (lf 1646745) (lf 1646745)) (node (lf 140204310388927) (lf 1153051256106614792) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3424565) (lf 8707745990788493377558) (lf 1105927)) (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 8265006121918684200988) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 16845553686) (lf 1925283) (lf 1925283))) (node (node (lf 774698310208405636) (lf 3178857) (lf 129756331606096) (lf 774698310208405636)) (node (lf 97318390292621) (lf 1144030864524427348) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101424440460528091144) (lf 9371954882630858309662) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 892973) (lf 138004548419692) (lf 892973) (lf 892973))) (node (node (lf 46731190542357) (lf 878288798956634136) (lf 8707746009480191049784) (lf 46731190542357)) (node (lf 64324987412501) (lf 100065222246416) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916741) (lf 116559910174766) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 82472499068936) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 864777994370547742) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 8264961083723387158552) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 8265105220901695832128) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 81373390077966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 129753378816036) (lf 11208351879)) (node (lf 12282290311) (lf 954863182198366262) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728433) (lf 6420241643651337650206) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241477) (lf 1441819) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956871) (lf 3211639) (lf 135256305746036) (lf 9731956871)) (node (lf 8707709976289488437388) (lf 6641512492847125954576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1130517868833275972) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626117) (lf 10201096216) (lf 8560181070686570725444) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 9371900831738748370960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 7379562419573154644020) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105591) (lf 134149546344456) (lf 2105591) (lf 2105591))) (node (node (lf 1286299) (lf 1144021518340046878) (lf 1286299) (lf 1286299)) (node (lf 11584834534455200006170) (lf 8265105198911463276568) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 139653010145376) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8707800029585975410702) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 8707800032884510294036) (lf 1597575)) (node (lf 10551960982613777399822) (lf 810743601377476654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 7822194192156302082076) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 1130537656016338952) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187435657) (lf 3195219) (lf 15839133804) (lf 110511187435657)) (node (lf 828759099600830600) (lf 1008913531800387648) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11953940565910645915652) (lf 7896017198347805163550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 16375832692) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851336) (lf 3506559) (lf 1153035864956862502) (lf 1225023080250851336)) (node (lf 8781505959783715618958) (lf 7379409277394614468624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 7896161321232462676012) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880243) (lf 1130531063778312272) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546408279848181778) (lf 810737553593761820) (lf 9003074071839315427408) (lf 84023517546408279848181778)) (node (lf 135801968320663) (lf 8264852997332330070040) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255833) (lf 7822284278442500816950) (lf 15101255833) (lf 15101255833)) (node (lf 208914994659388) (lf 8781532959386884407304) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 792724803948953622) (lf 4630683653)) (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8264952078723155656732) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 10403086356) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888517) (lf 3408225) (lf 127556503011396) (lf 24740957888517)) (node (lf 15772016811) (lf 14362894422) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 7822320294045380313118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908937) (lf 1130531060959739942) (lf 1908937) (lf 1908937))) (node (node (lf 936845489248239752) (lf 13087408144) (lf 1071984266475061352) (lf 936845489248239752)) (node (lf 12282405043) (lf 95667175669776) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 8264961095818015064110) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260759) (lf 140754334695542) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 1144021518205829148) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405158271937314840) (lf 7822203197156533583896) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761883) (lf 8265105215404137693238) (lf 761883) (lf 761883)) (node (lf 9445881521099197104318) (lf 90169349013516) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3178809) (lf 8707800033984021921814) (lf 4764803079)) (node (lf 1368103) (lf 1008905283517022260) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 8265042150715703230492) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3342697) (lf 17181573200) (lf 1171471)) (node (lf 97318390243469) (lf 1008923970718318659) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 95669054717996) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906717868) (lf 1130512370469748792) (lf 15906717868) (lf 15906717868))) (node (node (lf 46731190509573) (lf 810737553325326360) (lf 1153030368606601272) (lf 46731190509573)) (node (lf 64324987297813) (lf 7379562399781945344016) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804037) (lf 7896161322331974303790) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 7674521149379438624776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261038683667218440) (lf 10940039198) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622745) (lf 7896071238244798824472) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 117661166649416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 91268994875406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 17181212708) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1008913531129298998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 7379472335485979164702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 12349300792) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3342711) (lf 1153022670682914852) (lf 96217938911371)) (node (lf 61026049777679) (lf 83572547584016) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 7896026213243641315372) (lf 14027415751) (lf 14027415751)) (node (lf 1144045712696983726) (lf 1130534361507938372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822122132367603810436) (lf 963853888912908312) (lf 8707800059272789360708) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 6346382606463792283672) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134471) (lf 8265006135112823734324) (lf 14430134471) (lf 14430134471)) (node (lf 2023609) (lf 6789149491433807593480) (lf 2023609) (lf 2023609))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 6420178592157042720796) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 9371954913417183887446) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 82473304375316) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p38661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc968c4530dfd4b3e05680d48a7f14fc39148ed920a23b2966c23b057200aa957c05f255d4b2e1bf826ca593114c23d52c78fd61f3e3e7888909654b1600e865ca5871a74259c48909654b0641688ef91c223ba95fc33f08294af6029817ea57708e4355865ca573478c3f552b78296160c2a452b580da49fa959c29505d920a641489050fd94ac68f188d6a55f1224259808b1112240c3f552ad9dd20d6472752ab8aa24aa648688a79202229a953c6fd021a146a952c48f09de4a8e02484a8a54319743cb871d0bbd4a7e1fb8875253b245c434529b887e11a23f0c9090fc24a6645f861ca52f10742355295883e1e72949c5e50f35126e243849aa5231224257528f92062222946c22f04894a2e03780a4a5130a84154827301494a1e212879c8e371e5c38d5285890e1994267849a8e371c6c2ef528386b2199c01e8246a5030eec42fc8331206217a93fc2b70166043293ec14502fd49ee0d7860f0459037630a84630f7d036606c801101b947a622d91e8a4f3498430e52778f2a18343b587bca4eb07d4223818d043949a621f9268a4e7107c2f285f924e3187c930c46d24b32314463887ca43b07e41144fef8c0e3fba86cc2b7064a0c72843c5e30c313fbe3ca87c71fd7115c3df48db8c0207d40c7821b090b15f40c3c7e3103d06060c08013030d120e24283f90905218e02984a4816302c406b480d8f2a1d4c3de85d10e451f5e30f87d18f561b768e288bc810b0c9490e40839202203202bc4610f81002633b84a2800f016c02e805f00b2043c04280830dba00247f3902f2132421c18580570d12001a1cbc6670489001e14590cb000e0004140828720e21f5c855405780ae0a2c8658239000e0004143827f21560a041cf907121a2199c34687d08013045c02d8059001240c42848fd88013045c02f805900120e5c7f4924721b10e5e00480590a12141c7f740098dba045c0418085021e017402c8057000e0004004909b1fd24224185828b247a43541cb82810d1642b483987d78cce1f4635b88d911b61f443eb882910c609141de82c308ca0cda004c05d00b249840049259051614247f54009810a017402c92590922015c358850900123f962c584be801313640048fe48f7711743dd45698b1212fa2adc55b0ad2177a937c347082949b619f83a2a4d7014c0c15269883e11b2933c83110c1499648188d6a4c705140e447c18f2a1f02920c8e110c51b769208379010a017402f805900ae001c0008fe72132421c185823904fe190432586890d4a0a0486590710cce1adc46c87d11052091416182cb0dba4332920c11700ba0164920908924b314247ef524186f2045c02c8057247a490484d830b1fd1490602b8379247a045c02e805f00b2498c92c92410a12141c14583231fde3fac3808fed0cfa1b8a931c37900ae48f4042805924c20c34185828b1fde00247f55261822e017c02c92408957123c25548f18cfa128a3edd25f0d6d163e3ed88f08a0b13fc282858f0bbd497e41888d891631a1402a84a69063241441447df8fbe20c205ac1fd0169206e458881a904b093401547e9904a187c3f488c8a49b493440d525d8dca0c7292dc8bd0c3d49667f290970616421292bc79504fe1aac35787c0a4ab08e413f5253828a070a8d9c5f12365494615b83230639493e21b8210a49b245c45e524b82f205ac0155249856e0c72108c5f30421491e286851721914916919861ea4870f84217832f08f5490684d8fe10a124262115c61303f2042c115523f8f2a184437e87bea47b08e4358827ea47710bc23f47f591f21fd2004c68b001148c60fb9230910b058c442880391c2200a441c905110548e645e88ab922e22aa91bc811117d48d64858848a467473c45f48b1922e241a457c8c711611f8e3f188aea46310c4109522f885e484a3ddc7950f75002600480010cca126c35b922d9106241446c522b8d8a1b6a914c3292435245648a870aa44f215c480890ca44b0adc18c52238fce2442910c0b70da2484a48ac915122e238a473d2030dae243c38587e58fca239a901c4272405487e8e28906a43b10bc23d521b87c211ea90cc3d72375485e1d5840b0641485611d823d0829484e15b82f2a3db10f48f6521190ee20464858810a41f47e4234483f8f9e20fc15a520d849610cc176520b829608a2904c493092a177a903c5390af947468e8870ea40b1b5c16952038bda480636b87a0a3ff0cfc8fec2b7086610528fdc1f30bda080a8fcd1cf10ed47de21a91f582de11ba8f9c43323e3092c17a51ef8426083c21a8182a3db0cec1c851eb8bda1e7a8f4c1f9035a08a28f3c6810951479641391e3920620ca8f0d1b507d1477e49091dd88d221fe3f4887e91971f3c465863ea3b71eac8ecc91d10a323a4428484d922e21328ebc145005547560fc822aa3a71c2c3d091d191ca473e4858908a39b07d4220846d043e472e43a91c9922e206a8e3c91f1047231c41151c5922e24528e1c0b705e5470623d91bf87f60e8a8dec3d5237710b423d51b988660bba8dbc46d236b245448b8874a36710dc10951b1887e46be20e81f308da02f443e82050fcf1f9c40b51ad83e602f4102811d08e3204448587fa842307dc0b8821088df07dc10843e988e20fa423751ab83e6179c20e82028c4707d42fe84410439188631185bb0c4146a61d9843d08dd) (ReplayFast.packedGroup 6 0x87210dc1f5043509be118826e84cf08c413344b5891212d2135c23104d509a61188268896f122425b481991022062400c88110012266463889890e7231c46247d590e61f523eec8730fb9219e439886690ab22ec42a47d991761f62446c8bb1119225647488948fff23a43ff48939202224a42bc90110ad21be485886e9087242c421489b922e226a42cc91710b121b6470886c867b238419e48b391c223ea435c8f910d5210647c88408a77241429d47cd92061f3231fc8d50c7d2286469863e913f234431f489d919e18fa2e2c8b70b89226e45985c4913322e42e2486f916a171229dc89f0a7521b6450853a89f3227427c486b913213e242ac89b09f10fde43783f6908b21b41fb484390d60fda19ec85506790ad642182b49083210415a47d5908a0ad2006c7d500191f4e3e9800c8f9b1f3400647d98fb200323eec7dd00194d260fb9348a62b01f498a533980d64ce213fc23904fd4c0611b93008a7f1e5c29f42458cd6091295bc495256d4b0e03592c2a4f707e493d4863891e218a042c45301093fae3ca8fea91e3123c4784009891e00228d9c1f7236505360fd814c8e471e5c39142c184760b023dcc7950f711ef63ca87bc8f7f1e543df420d83ee0832107c1f7041d08560fb821484bb08dc12e44a5891e1292367c7990d9d12fe24884be869708f41a54549892a1522113c1f9044d08b60fc822c844b07e411251eb885647aa253c48f094d128e24784a2a6c718449b1535f8d5a4d7a93bc45d24ed03763ca80dca47b01fc91e48b1891e22c2992c40b080a0e8a257c68f09124c942575385834a00aa9c1c0ed00550bde2f9818284db1a44118937904d90bc617883fd05ed4e062e5851ea4cb1a349bc931e8753139c2488589075147fe2e385cb0a3520ce347883324ca4c12444c45923fd205e40b83f7118e21ba41ec873107920ce11884891066222413684b506f215c40e4537f8c1a015a9bec68f0f9d4dee0489379a5621ada9bbc6650d1e4bd29bac77709054dce45f88a5921622929b8c23905494dbe90884668ad71c6c2ef814b0a9115762b5855ca6db08c417f826a893b121c24e5347846209b2996c2310d224cb299bc231268e0bfc99b52c78d1e4b1a9b5c11101154b8e03d8239073e4b8a9b4c68f09654d9e35a82a8a6cb040c015522da45a4c1246fc6c50db11fc646f87f0a6c71bf402b5361907a18fc43988d489cb01f427245598ab2177a28ac5150bbd4d7e248807d0b2612fa986c06726194d0647d88e110720242466c05d2681202622187d78bf61f5a005c6930d821d3c47b88ff120a21cc46688090c7e002c0d0535d88a20e92290c1d706ba4a0228ec51d0ba614829adc66d0a9e1cc2940c37f25020242276c67709d923ce41e873110e623ca9acc6070c6513b62b284ec90d3245c43483f6a6af21cc40444b1891212c29aac37d26714d4e0f6804501494d4635f80a4a66b01ac99a9338a6831a6c04887110e9e4d0441e534f8ec20e9a9a6c06b01224cd699a883ca69710bc17644a9891e12a29a4c5f3041d20164818804a65b0df41364fe5891e013c2534887911a221c3a7409184620242114c22925d91396351849109ca3f92350c48907164c7499c932d111915a624886a109ca15a29a3c69509654d163a9865ca68718443e0534190e623fa99fc905119a18fa443c8bb11f9163e2c78886a67b1d3c47588f5920623d2965c23100ba024634d92ca811f023c0008090a4c7121c01a849c83cb079493144ed891e13b299dc81110391d4615f84148e9b1d4431c874c89db014c276533984621a7413644ed89da12a299bc88d265a09aa99ac873111e4b0a999c4630c2a4872998c8dd0d6d4c3e1be835d25024c3a997c56502fd0b5e17182d708294cb645d883aa657194c37f532985ce035a993c6610d6d161e2c385830bbd4c9635b9323a51e235a951c49109be4a8a952c6810ac64a928f3c48f23cd4c8602d81a10006023298fc38b261d4c7634c857709694c6e982805f11ba02343f7c8bb0fdd0ea63568073097d0e9e1d3840307514c66021812325d14a0e1179282a61f08c498753178392071c00980fb014920de41b87f791f21fda98ac6590c9a3f92989c013001e070a988c00f03894ae6118826b25720232987c69100ce09b2986c2310282074c1be826d034220e4403c8e1100d0dde3ad875d038d0dce1bb83fb06e54c2e3028632a61318fc3a488cd120a23da91fc461247d072e20f842919d1071e0e5801b038d1eee3ae87ba8dc711042fe92788dbf05140be46438dc6190c36f5307921e212e474884aa60b1a3c35b5303855a0c1a980c68504b915762ae85de92131bbc18389091216213a97fc101005509fe22d845f04fd4bf636b91d2a5f711641d052f9828a071297bc6410c861bfa8b2d16122ca1c048b152e7875e2f828edd1db060d237e43988de90934b9c42452f58d6e1f3e3e788d6a5e71a3c3489114848b08bc01c82cb04894bc60a28182a5df05ec1b852ed815a0432975c60b0bbd4ba605680d6a26b44cc89a870122614a761fb929d120d4b9e4858918a41707e490585dea5cb08e4971c6af04fd436622990d8a5c3171c2e58518a5bf0cbc1f184828453184c11452dd865e120296dc92110e30fdc4408870a5b30e4496bc91b10bb240442e422b88be08aa109c1f704254b561f1847aa5a7)) (q (ReplayFast.packedGroup 6 0x1b5c3ce54e184e20e9aa62c76b2989537e9928318a9bb11843df54db8be247daa6cc91b0f51535e8da87a8a9ab115c3e394caa9a7213418054d18a8a0532914c4532451533622994cca99f0f94a5054cd865211eaa59c603089e1d14a5954cb885a0f5c23f54c9a6be23ec1d15499a9322432a63c6ef298553160d983a4a987113c30187aaa98313f405a54bf88a60cb423d54bd82de0832a31c14f28c55276229949ca657193499554bb88a211eaa08c2ad282152e60a394b78e3a1522a5ac42d08fd4b5e96b87aca967066c3d691c704414d663e39358a4bb037c92e54b190d2211c167545f8be2517aa57c453295b0f6423f54ab8c223faa405c3e3101552a63ae87bc90a7208c42954a78f8a48faa52c0fd0639528e3e28482a94310c423f549f86521202a4ec32d24310b4e15682d2a9371cbc1b154878be21f0c3039486a933229c2aa40f189fa03c2a4bc25f0e7a0e9aa4ac7d91141524e22187a8a78311449e0549181fa0c5aa47c4250e5e1e7aa46c8af0af9522e1e4847aa913092c1a0836ca90f14cc3195481819a5202a42c2b7064e03f437e84610639520e37787aaa903031c01540f181e202d2a3fc33f06e151f68fc879ea8f71cf40c483a6a8f311a4a3bd1f90f4151d696b87a886c710941b1879ea8e7217440f5471886e51c22a0c541029922a640c88a8a8e317c4a1451d1a3a21e6aa37c3e508fd51b621585ed0da21e82a35c16f06e151a6125836ea8cf1f943865439885e0c94a1c546589761972a31c72506e151861f28482a8bf14cc985545d87ca0cbc241545b829e0dcaa2cc17506e1515e03b802a922b1bbc48a54238c8a508aa2ac8730c31514e1ec8482a8a303f486c544f88ae1f142404915922a1eaaa26c60923d1512e36b9203260e0b3aa24c851060550ee3a2833b2875511e22883cd08fd50b622f942ca88b471c10f522782aa080a1b1d22706c5510e20582ee840f02dc103544182f611baa1fd21f0f3d50f64538550a8774b6c3d6543988a61202a1bc453063950d62f8939aa8671d143d45431867621a2a17c161040d50b607c91eea8570f84405c3350905076640581d8915f22bc48f5429819e084a405c8111015509e176942585761b62a11c6530db146ee22883c1237550860c4941f8e7a0e92a0ec271062d50662f89230a08317c41094f8188a20f2c23f4f5d8ffe20827acd0411eba01ac0348f589ebb41047c080671eb9410602d805d00be41029e2c1e325f14e36274938ca4cf4fb41ad9266a3af01d48eb531d80ee4f123f5c66700661fb43f5883123c608bc123931d08420ab4a0c541b811a001c04754198d22017498e934706762116222830710a22112660c54f1981505e01a88d2a82b1a142758fe4a8271a4435b541190d2211c169540f90d2241c3ce540d89a64e82120c35904814fd634293f4a817183c8ea5409915a15e2a03c04f09491fde26d87f6a80b198ca01c03103ae234aa00c68500aa12aa9ffc45124314ff636682c0a7f700d404653f98bbe051c2a4536b805e01649b553f78b16136c47d53f580aa12a22c2c4ff0aff16142bf85dea6631fbc99853f385fe4c729f8c1d101194fbe2b288628a2b144428a53ed86b619bc12353eb8ce2126a9f4c33f07494f9e1239267a4ce0eea9f2c69704d54f8e3e687f301814f861ae81d3178d4f7e0f4928aa7bb019c1be9346a5eb01ac3488665098a4bd29edc041098a4f4c12353c9a79223629ecc33f08b20e929ebc433242506a60d4814ca7ab114c8de53d39062236498252eb8a7a4baa9e8c3d1074d4f3e217847b279b101417953cba5b61e9a9c4d38903414f264188246a78f184c90e539f86fa4e7a916c691274136ae332922d1b554f1618a93c38d5649529c1c14527064be22b0c45b074915662b08558a7830f2c23d53bf8c3a4ef643788bea7770cfc1b653b9857e19729d7c1ed275d4ede33988dea76b15b425553b38c961b629d8c45509014ebe2a5817ea75b117420a53ab902246aa9d4c3fd04254cb6033932ca4cb199493253a791ae4e9694792c2a74718548ea53a18cca1ada9cfc66504d94e7633186b69b5700ec9424cc18cda1272653cca7198206346d54ca78322063c65347f78aca12a2075c7f701d54e6e218846ea7331154112539788b608929cac37d26694e4e1a0814ca72319dc25347f78fee1f4a9c7c3d3074d4e3603988f8a71718541165389900e003290bc459242d4e1e3098226a6f7004c9aac06f12094cde8e4821ca63b1a44135531b8d5212fa8dfd1bf08f9245e48b92c2a62f19f425352b9828a24122e8c5d10bb2146a92bc0c50055481648c91cf240547be30491d4a3db17c421a8212a35b17c4107483781d620dc1354917911e20f4135490b8c26118c8ea480390060032482c1c50392116c481c61323a924063c0848291f71ac425f48f98d4612fa474c5e70c3915ae904856a91c301d498b48d580ba4ae2469c4cd263523460fb91ee919f109c8d648cd8d224dea463c695266d231602e9280917708e492b48b98852481245bc37f1199148602e85208d4301ac35048b589124c721cbc06b26a908be1178396840707cc101421983ea086210fc1f5043d090e1178242849308bc1244241845e0902123c22f048d08160f98204840f07cc103420183e6080224fc487093d22061d791ec844307d4110421d83ea) (q (ReplayFast.packedGroup 6 0x32bab16c43f2c5958d602580d6ac67084c237804b25d158c690883e8ac5f3f0c84d81131fc149fe93f92ed241958b621e8d3eac57045c7e1524988c24922b14c0ad2419589e1a18414ac4b039410f56238f3e178410a5621abda0dd2b0fc415242a0aec32e561d80f622eab0dd56b24e9586601081c8ac2f0cdc853561581660b02b09c61508c61f02b08c6d7213d48062f49200ac1f05ec10a436786ce0bc2b06c6f90cb91d963b2865caba317ccae8560b8eba4d8ab04c601043d581e9b18779247d581614782f4ac071d2c459889eac0303940c68218abff0c8c85355fdabc631d2afdc45b0829510621a9440abf3066c300821cabef094c15455f58bda542aaf9c33f04e20e8aaf1d2030bda488ca854aed876642e2364c41f15da2ba439c87370e6a578c6fe891112261f9c43f926908da35a421d8441087a335c6e181f9067e57c43cc86c91112105469484352b8e31d2af8c65d0ebe09f41d155ef8dae43c2af6c40b05e957ae1b282f4abd31c9c99f55e78dae451aaf1c7250e72578c3cf475f8eae1d7c32e55e5909a21d22b0c33f0ac1578e2f48dfcabc310d423755df84960aa2aeec60b0a3d24562268914a89710aca25483780c620daa9bc41f2a6d4f6e33893da9b5713246d55377898a4ddaaaec7392ab9576e34084a2a9071134a4155d98bf2481aaadc6632aa13be6337955a9ddf3bbc77c44b380be12caa62c45d29894aa621292a8aa9300c4aa4546b886a51aa913c423244d506e017941aab9f10cca344241807a09029f9c05d27e54ca6027932890db1234436453b891a14ea19ec23506790ad611982b48fab08cc3ea483f846620fa420c233108121ae245886a89f3122c27c485589162152987c1d3261d566e30195cea8671124a1955558856566a3acc6110eb14fae02093eaa91f01f4aaa4cc18bd2523a01fc03f19814f1603793c4a85310dca1454418be651023fbc0530fed4fde03e93f6916b01a445a55d788aa47ba943d20f250d57562188210ab87184cae153b58d024ed247dc07f11f54c0602a9300aba71154a8d55d188de084c056924aaabb0cfc0bd955cab9f113c3d45463885617b440891cf0406518c8f555cd8bd2055c2158202ab9709c497d54338bfe50caae4c60708ba1ef2ae3c5eb2a15571630191c9238a08741c087a8ab87117c085822cab8317ec30e55bf8682515aadec0cf297956ee0c68622ab73116c19f81ad078a56de3ae83a4ab6b17e44745397837e4e5a242c48504390e168e287ab0f4e170c1c28868ab6710d41084163814e00dc0b155b18c02063c10e55af81f604e2ad6c5fd0c3e1f5c45e86e52392436406f821eab57184cad4c0fb23a9569e30e95a58dba1ea2a0ec4592839568e30a84630f79568692c861eab3f06b422d83a0ab3b102c1fd824b05dd515e18c831d015a515aa21c433288651a2acdc5ed04091d6637b87590f71566622b8dc4ab2f206448987a0ab2b1d6c3dc559380ee4b92ac8c6f10cb94d163ac9344a717118c9c5558f86f60c02ac6c67b2575562e019866711a54ed602993b4ab1301bc0a281e30391556e1af82468cfb19f4aad5587851e0dc2784c37d04d93bd603a81cc9ddf3bbc78484c51de9245e0358916918f01ac4635585808219c494652c5803e4b1248bc69d122d201641388050341126e332849aab0719fc46f558189b24c5aabfc4d9116155f692287a0aaf748cc3d04f1d878e0f7c0e3480380a6200a2c7c58f26b53be677c8f1c9e1b0c2c2914ef99df23c32abcc17f06e955de0fd81fd0caa195c015557590524a0aab9c6812ab555c68f2928c8967131c259483785fe1a5c41b556f8c06087aab6c5ed08561e82ab5d1cb08d54cbe425887a900707ec0fb932e82c7200c0b14e939d263a12777c4c9099e3bbaab1c3d30366558a954c15b255155a632495689df3130c77c55698cae1b82ab3c3db053d55961768642aac71d841d255619d0a131c745555f8a620432aaec3c706e1549e0289526aab713ac2b184a2aab307ec0fb805102fd4aee36292baaaaf08dc11c82a0aaab07ec0fc858b0389554e3f788dd2aa31a3435b554f8cfa129e27584a6aa9b19cc36d554b86b60dfc52247df8fbe18faaa4c05b03a20222aa3c3db06d955168f282449d273a2c2628e92aa87134c24d55418bfa543aa9fc0a109e954f6220846a89bb137c26e82a2aa771a3c957553984e20f3c15355378bca51e2a9ac43d071a54ce235953190ba21e2365c7990d96177aa97c23b04720c5aa96c5e7244d54ae0db81bd005554a62fd81f30bce21baa93c36b29e5549622d860f037e4872a91c5f90bf63762a90c5e72a15547e22d81ad0449547630781af044d546e30781af2439546622d81bb0449545e2f3950b246e1872a8ac5e72a1648dc30f55138c420474a88c8011191543e10f82d5a49a1872168c2d507d60b42a86d1c52392113ca61821f0dca037c291550b884e02f4102517d8bf617f465d4faba2fa3eac2639188a55317a439787a32552540aa84c32b0279541e2bf851aaa0b16042ef55038a721552a80c6ef228553fe3ae94fd88ba53ee30887bca9f31ddc1d354f782de0dcaa7ac41b05a553ce341825ca9e309cc14f54ef8c1612f429154ed88c20c7e3ad860d0f790c6e18f8405063553ae0b89348a97b10d4a5e54e98eb64d8aa73c09d0551539605b8138a9c7) (ReplayFast.packedGroup 6 0x1bbc85c95e506fe1e9a3dac41f088611b443b91cf2ca25a44408823d08060d043da844308da21d48e28c4d137650cc63892ff24f55b261668df6a3e335a49348877239e2044219841f18ea17b4a3195550f42102c05b86d123e158f62f0963cad8f17848fb56c58f320aec20a56b58866096439b836ea70b10fc219833f083e11b443a8877239247148e7946318ea5ad4b049384ad6b0cfc22d81ad074a1cf43d485bb2d6a1e7ab1fc1f523922134b1f8868ac4b180cb124385870a0c0ab59c90712265aaeae291dca70b55bc60749b983564e124dbc24b2d550b364dc89b7067e531422e8795083e5a14b1d846d10ea21dc8e49235239e5acc0fb843502de51ac20a836d0e4a0aac11f879f0bc216ec10a80b72d860b3410f80e519c95b0e45c8c86ad675accb5356a5abca5a9a4dbc9b72cee58b420f846d10ee473c91a89b713725a9421a816f1a361b5c3d085e10b7608548e680b705a6324ab52d62d083e11b443b881110ea472408783372d5e5a2c84a82192d4e0e04b59875b214926deb1689b9083e11b443b91cf136e5104b3949b7ac5a107c23688771022118c0fc89b90f2a5a9c4db96a5029e059c0b993a323f626ec97f56a799ca578c61956a5883e58b42368877239e26e4b288373047e48d468d96238dae0ab416749b98f2a26e419f845d2d7e5a94b1d8433083e11b443b91cf28c658240fb816f28d610541b6872505b2588ab52d6bf067e5314b1d8433083e11b443a88772392473ca3196a728d65a94b4356a7ad4e30cab5fc45d067e06b4adb49b9ad7e26e4b3bccc901ca356ab04cc0f01ca30ca4dcd6bf2c5a107c236887510ee47248e789b92d4a1e7c392824b29ed26e6b16841f08da21ec3ff8877102221d48e496bf021e0d343d286bb1372354c6498c330a5608648fd811f0312053c04081f0937358b420f846d10ee20448e796bf10ea4724b51879f0e4a1844b0486e50f4219a442687a52d865794183823105665aec0a7817523f631b46078c4d13721c9c10c968f04c64c241be90b6ac1358b420f846d10ee473c43a91c92d461e7c39296770f821d6cb618d652c12324ab3bc4032ced5b0e43b881110ea472420f875b2d4e1ed63da91faad7f10cc0fc879508c6485430a96bf23aa4874a5e81070202069406896c1958e00aab5fc463086607e43ca92152c5a107cb5d814f02ce05cc9d192ff13765af6b3e91faad7758b420f846d10ee473c20f965128f9579621f83092bca49a2b5cc46301be4e8ab5bc2590e6e0dcab59c87510ee472440896b2ad6b1c94ae756b3ad5e5a9cb4796b1abea3492b57cc872bea303ab45d68b1a014bfe08392fead5b092c368872528855aae1b696a986e6567439286d10f395a9e607968f18e15a962dd821f19915a8e2dd85ed043e303ab50c5ed0f415a7e1fa82fd071d5a7635d8dccad37112c10f5699903a5a5e2f49365a39e1e82084c10926c95a560fd834123f95a362f6842b2d1a080ab49c1f908c61e548fe834101ba584c3b7969124a2599e0829666ad23095c0b98372ad1f03942259608ad1b488c8f5568babea3132b44d2ed001e4ba2b43c7250f3d5a1630a91e8ad0717d42ef568182d205dc015567fa3960862b3ed21108d959ee0d695c2acf3472c23652ef886a4bbab37d1cb043d596e0cd902aac7710fc2208c92a68754ac90e47bb8866102c1b282ec8d77596cb1d8d8f1bee1aec3dd8777268522ee45d807727454d0e9a186110f82100cb3b83370b6e59bab3bc41f2c5a11b443b91cf2b1a573ab37c80d21294d0e22e93428f77107c06e87bb2c5a11b443a91c90c221ee42db875b2cdd53f612f926c8d7737dc6c7963b2cb61aeca7e85ad2ceb107cb39891310fe49a46ad56739a3648046f754fda9fa107cb16846d10ee473cac68879010616842db824b06e6053c6f98bf11b6a20340c881dcacc702dcaaa558d8e4a1ce4abbd6410f3d53f619f87832b9d28fe35582392b1a197415d841505ea012cabb47b5829e51f235dc7b50d7659143ae85b7217220365f883b31b691ed6b0b86bf083e20343da87930eb61d742db962d08da21d48e4966e8f6b203439a94fd0f6e1ed47558a3ea9fb16842db90fb217253f40e3966320792036219879503f2118cad19215101a1a9c3ad875d0b6e1bc4962865d005229fc570898903920ecc0c89050a8fb092c1b94a3f8d4e10cc3ca9215083e1c94378865d147e482493485e128f959c687a90e90e0243c2b1ccd011a4a58e4643565bacb637dc20f937f26c61d74115963708da21d48e48cc91be657e46da566f999237ccad88bf0acdb13ec32186ceacd72fdc0cd8b9eacd3102c1fe836eaccf03fc015566582ce00aa905d21d24160722b31c3812cc32f5c6df818f195d595e39287392cad597e2f487a0acbb0644815565b8dfa37dab2cc3430e45595e3ce879f0dae17a4690458f8b1e00fab2acd0107662eca4dbca19242a578c21a89b6aca71b5c68d480d86861cd440656518e4a1ce43cf91eb0bd231b2b27c91310fe11b2b26c5ed18cd592e230810b24a14dfe3ad937eac9313ec3675647868200aab22c7370f25590e21991fd242a0d0c32e56418bd237bab1fc30107060862acbc4290bda565cafa563d816e08523b4c72506e91d963b48764ac770f746c7563983360872b1ac46f2c6a084a9dcd21527721052b1bc441087a)))) (q (q (ReplayFast.packedGroup 6 0x43c35f8dc70a5614d484d4fdf81ca3f7ab8ac91928655c4e0a7836cae2300440865709ae1234fab87cb9f136e2feaac8c7c508fd11c6aaa847102311d6630887592b221efab86cd3f1aca35a4649970b8c02113ca19819b2d615c266578dc32e0f112c4db41d9885607648fd436586ca1052b82c52b023d4f2e222837f05f64f2ab6cc613243a5b648ea5703867e1d741d157018dca1efab7fc9190f4d5bf61979676adf71afc152567781863732b20c06f039126ee21589baab7f14ac3fd811eab1b115c23f482b856e0c5c91280df0dca20acab7557784b2510a9e9c01303914f0e19791bca38f471ca4152e589821ada13cc33f2b9e10ccb5a873504f14a2603892e4a3fb01c49e14a3f808a0dca4dbc6ef2c4a20ae8e394c284f35b1432e875f04f20e8a061c46501851fd615988ca8df3118437c41e18eba568a061c3dd03c2110c061841f147e593c191824b056e10cc4db817b2c811b263e590b883c30f7408782cd069a1aec06182b7147e07dc219824b06460bbc90680d1251219cc36c87990caa195c36295bf23fa573c23086c881870f7406141db8bfe520a061c41f03b6110c2368877239e21d48e28a3f0866092c061833f2b9e0db4392817b0f3e16ec2f487ab0dde3582061c2cd147e076c3d287cb17e22034125841f088611b443d87ff03fe0b0c1a690ff03c256348938f95053a0a248b691110cce1a44121882b10621fd446c86b70a56048408f8039014e030a0f0d0ff09821afc0f082a522da48f4333915f27a6090a0f0c4c1224e0a74144916d2222199c34887db0485076e51f8433059a0d3408786bb0496078419f83c32b9e0db40a7817b083e55dc4868913010621fc934846d178635a46a9843b010e1d74b3b81da83c30b3440683dd2c5a107c2338879010621dc8e7810f059a0d3435d8bf103c256360438de083c307845f855778e4a55da0f0c24b2b1a0dcc0a781e0ac830bbc36896410f415be606882ecadef1d84b7ac1bf07495bce0c68390ade3062490e56efa41a102c1b6560f8be6583ab6ec60324e95aee19f96b511121e5cb6e527b887a0ecc2354a3f947e5aec1e1927aad770b3451f84430f4a5bac43b87cb059a0f7420f90b913765ba2b28c18d20511da68fd91eb029e1da2b03c859109a475490e80df03120c041fa838ca4f70cfc221841f08da21dc8e796512b9d47c6b7681c8947f28fc93d83ad07d221dcb0391f118e94b069608730ac0f28fcb03927b947e49ecaffc7cb2bfd49ee51f879508c249ec19f88890f6a175c3ae8057061a0e8a93dca3f059a08acb1b96eb10ee47c4b748323212947c620f927a947f0f7451f48bb8c2a118c45d4a3f88660b348f887952d76092cb77833f0eba1174b5a95cf06da0e941d187390e6a051403d817f038a005c3068a3f0f815bbeb1d82cd2dd621d443b91c9083e26ec5c78c33189a580460756bb849607e416684330f2a1854231921d242a5bb4b5d833f0eba1054b5a95cf06da584c1d182bb0e721cd4355865d002e05fab5dc2cd2c5a5aecb7556ed868205141b656bb8c2a118c90e81892d755bae1f4846d083a5ba2b5dc2cd10ee5aecb74841d13755ba65c783b318995aee43c808310ee0b3420f89bb2d762e3c0a781dcadcf107c3cf56e58ed61f02b71d50b1a355b86201834125fe4752b4fd69f0f4d5b7e91e931d0a315b7619f888908b21e64af856db8e7205d41b956438d4e1db2af6c4332bda0db237cc6f90de6590ab6cc1a525fd592639b825306e558e669286012c710afe15f9648adaf1c0c08e54f589f61bc4367532fa65e53d273ece7d10855b5630091ccada702f47e156d184a20dcab49c23f06dd1ba615986e9060d58f6072963e859b0f7c16654f79d5a48521a1cd5301ca330a166c41f059a5a4c1a1833f08b251ac39296d1088611b443a887704e247148e783a30f3e1cf42dd87a886875a4c0b784350686107cb68844308da21d443b91c5246a473cb6986d70f4258f4a7b56d39a0250cc2d28d24ada30b346fb923f2d9b1ddc9b15693ad9a0cfc1a182cd083e09c4ae5959f031206ccb67844108da21d443b91c9102208743009692ad9f321caf18c0ead9b0d0c20f8d1b2d9610f42368877102257d463356cbabc63132a7bc79d29ee0b42b64c4b90a3956fe201840b2b7d53de11f872529ed5aceacd96b1a38e0872a10d59b28420872b54c81d04315a4eb588c70ad0f21dc236564b847a591a4dbc433064626da1a1c3430f4a1f2caff82cca747110cb59525da9864974ab75385835e570a3dace7b0f690d0e166834d021e1aec1a18deb0f9614ac29a8323227549ee19193d686870d0c0b782cd08c21e540fb91fd1112107c93d822b2c6e11b443b91cf270929fe91195548687043c1a686bb059a592cb05843d08c21e5415b8433083e58dc53e8c4d14fe36b40fc85ed2d2614ac8fe86e50df21bcc1a191d30cba1b4412c82ef06224e8ab3bc1890749592e20f846d10ee0b3493d8c6727af473c40885ed2aaa1e8405b86d127ad4e1612596a8a4f70c8c16651f58dfa592a3dace7911110b3608782cd0f96585c3da8d5a9377473c40891fb23d6053c392947c8f6b0b3420f96c9088611b443b91cf08661f2c3da94bd23ea429c16f85e12d0e53da3dad6c908860b3420f846d10ea4724b128877239e47143e593852ca2573c3da9677195e) (q (ReplayFast.packedGroup 6 0x30c3e5973d2cbe5ce42148847067e1144aae885319ae37f436b85e90f42241c48791c91096534cb1187252d25214e4238429055a5ce44298ccf0dae1bbc2f494fd2c1f241c3d04847aec65c241569739086a10a4b868cd72c7a1b5c423890705a61e8405b85e92c1e37f2b86c429055a1b5c37783852ea6241c18387a110a216ec48e9482acbf030cb9e92ef0f965d8c21a8c931ad210a436b970d067e1144aae94211ac2241cb2f570d81865cf436b84292e1a1694bb78c931ad22f0cb6e8d3e90a7039442954218c06113c8e491c5284152a622e94a8aedb0db43418370a5df4bbc061810f2c2d5d4639e8594ae1f116c1d156e18c265b82b61c43502ee0dcc026820cad3301f40e455fb867e57eaac6d7732c494bbebb184352b1a4bba9aec36f082a08fc15582cea5df030cbb184350f365cf49ae842925de0ab4b4c8cd70dae1bbcb8794fd108e241cb6197510f4153f6b9c91c5109a0e143d383032e121cf4a7e570f8dde0ab4214840308a20dbc657823f070a211cb115699aec610d43cd935d2ee24bbcb9c970f01865db4b9e52ef81865d8c21a879b2e7a10a49ae977119262f0c6b486030dae4bbc23e96991a7e5c3493a976f903a473c3d085e90b323582b4cc33f04160a041b752ef880611449778d3f1ac25a6493a535daec610d4ac6935caea302dc2f4960f199d4d76bb184350f36030cb9e935d1926335c156973908521b5c377976f120e243c426884b0fca0c1cba896c2a6bb5dd40619763086a1e6cb9e872526ba5db6bb6847ea9a710a407282ad043e08642dd81890dae5c643d1825f29a6241abb6c79b2e721144bb680e5055a07d40e7810f08525c240c6958f1fc640ac03a92ed24a608329aecd690852180c22786d70f3a241c8e491c52dba0874acd8d3f03121cf49ae5775aec610d43cd84832eea2f0cb9c970eaeeb043c0619763086a1e6c0b78f81297a532c201836d04a20a4406b801900425cd2b9ed73d19c95dce41183f6aee351ac20194caaedf1c943d185e90e72333a038c2a1055201c492a576dac4a58046e14f5d9eba0462bb1d76318cd5dae35e82a4aed3308c36b8429055a31d4ba1844d0dde1154bb48307109e21448e7891d2e9f5d3c3d057698dde10a415680df2ea647141c281db189a5d3463857538dae211c4719752870b11344268384ada305ccb685495888611b2130c26304c25252b4fc445238a2164b4f8868aecf1f140f05763aec65d04bb2c0c31a355d8e06196a6845b183c116576188ae5d7e3e294caaebb47e48f5573f855a02f4b9f56f5867e5bd2badc6ef060d5d6622a91d4aeaf14ac0905755810e3452ba9c8b92ea3044c385574f8b761eaaba6c60f037e08b2ba5c445089a370aba4c61323d15d1e06f8902ae03112c8e4884d043e0c1c2fb9700ac7b4724b1e96251b854d7619f935cae8b241c8e281daae875cf4b6797412e0e31d2ba0c2ad017a57d4b9fc815109622e2b9ecd292e0e321a429c20b2c4a097c429558f903a208442188512b1d5ceeb658d0088e302f423857398896113466b485390a60c02b9bc44503e6205ab9ac1f10b4a0732b99c61524115cc629a90de890b180424257278bd65c9ab97d2ed001e4b3ab96c1ab270d5cae2f5841d2e4f055c1015713847e5c4ab87d70f17855c8e0ab9502ae43005c014817e8f37115423f42798d565b1437f420b8c06113c19f83a32e3205d639e81892d65030e1ee82790416114c06184591b46117c65c84611bb61014201843304960c8cae7836d05de1c94368817517c25b7440e91cf0e72374c2f4879aae2f174cb3bc0c9016947ceb8b881e841709e410584572ced082e1ee820b01865c846ed8d4b04f2100c219824b2b9e0db4392817517c247cc14487cb2e0e1bbc85c8f7b197243d40ea86ab207a01ec13f51f3ae421b2e3e590a682eb05d40b797271ba6315c40c85e90856244c3cf420b87ba030cb908ddb1a9609e421d8407080a100c219972308b6368c125836d0f961bbc85c90932e3a43d43d3837d21f64cac35386ff123240f4309876d0d8a26ec2c891f318ae082c3655729a5fe4e1ab93c14f02de315cb92c42b23f55c8e06197211bb6352cb838cb8ae430f6413c8451080a100c219832f2e42092cae782ef0cf6120c3c082a900e24ecc92a47558a861d5439a9658ae430cbc13c84030496573c48082a084f309e4b3b571f8dfa0c82b58c44f0c065ac4a61571da1260dfc85c4fa3898a3e8a13cc3d904f120ae227882aa7af10ac9eb4279810a09e2b8cc33f07415c5e04181de84f30f7413c476988561da2b7ed21d00ea4752b77c43302ee03441065629920e4714a1953cba1023f8417f90a0a5134bfc112527f8b8e172c2914a9f8cf60bc2352c37b279509e606196fd08661a94b8b827708f6352c54d8a9f021e4a2465c927f01ca38c413c52898866030c23d8a9b153e07e413c46a584965c5c219847b1a964a2415486a524aa01dc03d8225197203947f05289886611ec6d1824b2e2e352c54d8a9f021e01c49448be12c5232e493f80e5031a3f64b7681c2ac534f1cb77824b08665bb4b20860f2c524752b77c24b0866011402196eeac5354ac9669628a5135c5c0389289086611ec6d18d4b021e026cb8c8cb924fe03947f88fe3070207a47ec5717886611ecb8b571b80860292b8cca9b153e5b62b8bc24b0542) (ReplayFast.packedGroup 6 0x5e3c8e495c52dba526cbb9859b1a411b2618995e3190e1b248df844108ca030c679842b08da582c43b87cb2d165a9e1e890b8a37f321c22080c319e6043c232842b066e11b443b83d12d164252364c3132bc6342cb538d0b065209c41e486c908a21f143ae91be8d931b24bc756a7abc60c4ca7d973cad4b32841d78caeabfb102cae554fb88ba1d743e294fa8d935d0cb6796a70d920f2419484592f1657f2484c90910255a761d883b51b455a2e215977e8e670d14ae543138e660c4c633543b86220cda189d78528760c4c2f686c907d221dc40896e286271b241d7973a81670c4c059543b88b60f44a1d81ad2d1618543ae938b0f8253841d380df0d921b9412f96a4ad1710ac08797852bfa1b24a4a88771022473c8fd91eb06ba570c19b976ea8771b24bc29737102221dc1f483b52ee53f5622286ef0bfe50ea399c73307c65d9c7ea968b2ed230cc3bb91c0ad17578c68d51c184e20ca422a91c09fab1cccbb383e32f222054bb48c329cfb0e8c12f8302902b346cafa8815109602f4b538a1b855a22e2399c3e3018608ac73e8c231a0233cc50b8a1b19ca0cec7ea87c51a525a2c69295d30e66526c2cc8d20ad171bbc222833b084607cc0ed85ff0e8a246448d91c5287620448e7885d2f120ac4159955523f647ac1c780bb02a25dea7eacd01018633cc6118fd52d3a20644898cc12d155a76bba968b8b5e34827eac0c319e62ecc1d88fd49cfb08ac0618e7d1a665d0461f4e7d845639f43e296a72ed25abcb654e7d885208ac1f1968b06765a746199769055a111436b80dd12161b9406f8307109e48d48e788431cfa588c2df835b0f455a7619d969d2d4d5a2e69f8c4d2e7e5a2a96cc4490e8a4b64a1957918652120a399d77307625cea29fc3470e6614fabc7c80f0bda5b8abc6d1c905995e2e8e491c52842102c92e57898856030c40789072bea47ec8f5835d19e55e1e15b92211232207492e43098dde45ca182c30907e20c12bc2c0c3187e578c6795783ad1e58946ff859b1bf95e0633c82f0aeff20448e791fb06ba47aabbdc7290e5a0982a99d53311015cde2f69736aeef0d7c8f55775884617ac0b08202a93717b40b0949aaeab10f42355221885617b440891cf24414976227925cae6f489cafa8bb2abf3111cafc5221aaaa48843d053fd86ae02dc368886905560bca7eac10f01b24ff47ea56e99026215c1b05473833618041c8947304395abe19d969d855a10a4b9b95f4ad2f114c192847cace7030cb2dd7071b35595e011801501a95956026804b06d9583608a8f68ab0f055c7a34375ab0e0dd2379c6f32c194f4ea6693d301ad58e629184b90a691b1e3638522ab23003c0bf556f86e201441b754cd8032003c06b535d8c06113c10e4847889e5712166c44f2add030e423822b059a0f0c42382cd2c16030a364d5e31a15030e6fb82cd108e1164a6680c304e2564420f87cb1d5a3aac19f820b0d925254643843510ee1b5c3a8923521e219ec9ae55919972082c6ed46c9ab22321c65c96af08521b22ac8d591284210a440788752bea525462b55919a1634a420f844108da508443a54cd859a211c19491baa40321d4a7491c92c710b361ee82cc8d934844a4a42cd818648041668d011b4610a4b1b86d72e7611b4a2088772d2e36ea166d201059a5334214959128821b2465c8b9f199e58dc1d986d70bd251e2364d5912882533421480c324020b3442386c9088e59542368877239e59cab2ac44708522f846e986d70bd21e8448391c92b6253a46eb5591a99a030c90082cd0d92211cb6797752b224d8ca7483772cb65deaac8d5e32dd1533616692010d921e94061834d021e342c35d810f2caa2ecc6439755031a3dac815928ba6264a2a166d2010d921e94061834d021e0b34b4e8d0b1b8e1b5c29586430a6a435a900c8470d92118421695908d935ddca669201195e32e45cf83b30d914806a66977701861f2c36590b92caa48046e196cb2cae368a900c0c32caa5dfca2092011bb60ecc5fd5201888e10a4ae28875120e52549008dd2aeff5954afe84472b8a203cafa96e918ad5df623591cb2db95336423842d29995ddebbb82cd1b995de632190f0aeef5ddc21a9229108d5dde06197772ef2211c1949218aef731c4af18d24aef3211c06184532eef0b346859775abc6315ab2bcd010dae107c1ee8443292a21d443b91c5239e595c3d085bb0bd21ea46dd873d02f61e4c1498372a8b71c94a2d57739766578c5c755fdabfa34a2baad75517655dc60c8818d19a50c6e37280df06355dbe3e591268cf719ec36d425b82ee096c1b95765a3be1eaabb1c23b04720c62ba9d3070f395c3630687c0a88b530c227860328895c2633f86daadef1d143d656c1867e1cdc39a95f08ea31e643a846fb8dea1bec32e5693837606d401543878892180cacd83870439589e3cb9626aceb012c0268372a7fb59d468d484787ba211a059c0b327f94cbe997965eaceb02f46335655acaa342ab2fc41b08d958f68e4884d04320c040c492ef84be0e82423c84701865d8ca2096751b99242604181dc908f211c3e292ee908f37dc9778d5b2ec6211c3e584552eca0ab4214861323aa037ca2080c3089a2424b3954658dae1bbc79944fb8a3e147427d9464a9fb116cb7b54d395865b02429c5ff0e8a50cc29c81912919211e9779763086a))) (q (ReplayFast.packedGroup 6 0x46fc35d86d11b1211b4295887510ee21ec8e4963f10221ffcb00821905565e148fd811f17a2062405b814f010258140f848d38bda10ac0f9978f04c60c4c6e6963b08da457c43a88771022473cb45955523f65a848f580b701761b44396835710d20aac17a829105260a3c7b590af0222045c4698fe3215a142485547df86f2098cbc781a30f4a030c087842b0fbe29745308ca11a6635fc072844b0d76362423691cd0a5621d443b887b0c02472440887ff04325e148fd811f0282016c05c80bb03a24e223efc5ed0856068c22e81f304c60c4c3ef963b08da457c43a88771022473cb45955523f65a848f580b701761b44396835710d20aac17a829105260a3c7b590af0222045c46986111fc6491c42bc75d0f811f7e2f6978f19725dcc6e987df244e16bc5f047df9a960d8640791c92d1e16646eb426398ce030c6c7831303465e3cbca8423117607ccbb9826307ce0d84aaa91fb016e02e405d81511b9a58b4236887510ee473cb4596a123d61b44396872906ae21a411982ab0d860bd414882930b6e16bcb7b8d6115a64fd46f282612216443c2698f7e86c3204443b83610b5e374a1b0d62d08d9098e0d1861508c65e3c18982c312165bf490e80df03125cecb0986e52e7a0766211880f1026204440c884d10ae21dc48989832f2e5a848f5969d02aa46a419d872d0e5207641b08d4b15322a7401983050da64a3413187deae77062421181f308c607e43ca873d0eb607240a4841505565e6421181f323f63734b16846d10ea21dc43491cf2e755e6640788110fce216443b9797067622041fb84451a955e5e69f92691b455e560618d8f03465e3c3ae96130dca0f44bca81ad27160e9c06f825f1ab657946e6579583465e3c3ae96130dca0f441bc87a51216037c374968b10ee260cb01c3b51b99260e5e1926917c11ba62f68423216e5e549138bc317c2260c4c3843f24d2579443a88770d3621348e786e92d4247ac36a87292c055e56211880f10222064426887712260fa4b5091eb1a962a6454e86d50da61ca4182869b2c055e4e21792dcaf231f14a23578f83460c4cbc6c42f065e513aba5c6d105e150c622294308ecb184432e87650dee1f02affd22110ed068e18981a32e9657fabbec44f2ef94b9eb4e92e6af130d1c1d15765864609c422c882aa703171c9c05535864609c422c92248e47110cbb244e389c602922a3c5470e454b5e22492d707253f4e19d95349f133e247e9811722755e16aaa8c3eaa5f117c085952ea6a34d4414f5535875e54d2bbfc02100260352bbdd1c9238a497286cc10b21b1522e229832329150d8e39785e902b60d8aba5c1a325aa0c4ab9ec4232e7a2fc2b9cc4232e7a2f5ab7bccc11b7559ce19182b70216507296ac453085e0c8c96a54bb88a2522aa51d7751bdd3e562ff96f68feb0f9c85c41a3834637da171cca12ce634ca0d1c2e31ab65ce44db8cc8833f0f44217832f297500160d18005033d0b8e6ad82e329465d2c06187f518ea370c6cd8ddb083a0ebc233887710225dd46fe85ed244e3e523fad74b0f961fd2b4fc15b18d91fd6bbd82e329465d2c3fa94a30186319c20e846d10ea4714b4f81db0b4a365ab4fc41d08da21dc4088875238a5dd42d785a51bf11fd618982c30d965bac43a887718ce030c20e8d8f1d525a2c85c8299050e0a3c14d8f7b212641fc874823100ba1a440198667251a209c41891e311b24d1c35b833b2d3e021c4348741130e1fd2bbdd74b1b995dcebba9223198137e60ed8df8a3bb10ac8ee515f876a4dbc91342e385c6457a8eec919124245ceb4591dca2db1434112515fae961b2a171d74b01860b8c63a8d691b36376c2f6926910ee2044bba92271bfa3e562d78bfa85c75d2c18987cb07a20de47ca977305c60b741728fd120fe43c4122882723c6457c87a96710dde1bac14582692125457e22d83790c26475428b850d21a6437c99c870721260a2c8744f95ae96030c7ca8c331a66352c211844308da21dc4089775222316bc6b04f95835a5d2c1e8845b01863e546bf92690dde21d411291c5109a037c0ed83051b2e097c9a74f95ae963e548888c5724d221d443b91c5239e076c6608c710b3631b2888c4232d16246443b81db292a16946eb4f95835a073cba587cb07a2116c1bc86ef22e6089428b850d22be459c295933522220a2c140828922da43fcac58f94aee75d2c18980c3217209e46998bc3076a352a13cc45b06f207e437790f50c2648748ea85170a1a434c86f852b266a424c1cd82789cfb0fd419c8e7caedf010c06a57698c821bfaba5d74b0625486e22a921aae970cbc22a9743885e4b52ba0c19125b15cfe1a283a4ae7b05548fd573b86ae47aab9bd78d10e95b9621e84431b855b8e3b59362ad9747248e282cd2986037cb6556cf8c0237fab65c6e506415abe06e83111215527e229949eabfb1174b7255c588a20f2423e54df8d461972a51d74b1a7e11246b4521784e2485a189c31318cd526e35f82a6a4031164138832907924804411891f2b36530c39e86e529bd48061e48329089e180c166821d01be0624afe941ca37f49a48e688770b764d9240ac45d0eba1b263e287bc8627205418995e3190e1b246808447085646fca4d8d0b240211b2a4dc8150652578c1898c870d9234048df83e3294546fe0618cf30676111c694970b1a4a) (q (ReplayFast.packedGroup 6 0x213ca4181db2eb60c0c2e18b7901be1a94ba68b5aa4570cecb1c4ef58dae4aa20f0c1e12cc111fe2f98212873b234c962865c868701b4b8880a484f30f441389325283905260a490a6834710c4a27414984f248fc1ce814904f218440d187b9073a0f9cb9e8ff321f64c74b8e8db483470e740d181498b6e0524087847f0685068e13c875b0346043c1ce83e72e7a052485c8ff32456564c77a909325cf0df481e4ef5af0a3bd2915cda3195e107cb00439d8346043c19b82c32e7a0e74143828f05360a64849907f21d23dec01986910cce08bc41888d90d6e130423fc52b2e610e7606192e72171068e0d18279073310c422b847e83c35dc4b35414984f21e540d1861501ba0524563890b03c24c74231921d03ee0e64bb48149073209e40d1861501ba2b1c48581e1263a118c90e95a303ee043c1ce96f9086e5ddc35e922b2ca6451a1ccc14904f2568c3a98463063e1e540d1861501ba4ec456381e1243a5bf448581c9004e052c0a2923f07321d64b24c3dd2c915da6a5e84352e7602b490a89b8adf3242c23180dd0f2a485420a978b016507860f082788e3f0934b7c439983ee144c2ef85f32f1e36d20a4c39904f2118c30a81a303ee1e54087871f2ed2242c90e84370292485456392ff2f330344bcbc16d04191c7e13c84630c2a068c3ca871f2dfa48740a4979588c6078418f81c8829310dc0fb8149028a0b5c106533589824cd2bc7cd5b1b9a363cb788deea5cf36d49738d8e8e3f0e6413c810f2ed10e761ce871ea7fb10f49fe439984f2068c218879b07b20796ad184310f36118c30a921d07325bf448580dd03ee1e5438f841501660b5c106831f03c95e2e23196d9049a5daead1875307ce18548f480dd12164c7423196d90eb2026cbb557879f863da40888fe0af0b008400d810ca58b4b14012810caf0708f4013801d038a0eaabbbc3e7054e16dc04d93deaed35abc19b471f82921c7ab9ed4ff04f15cee1ed825101360a7a38fc71f06955ce6b579460908b0ab4422572d8d7a026c12a82a4a8e70cec2239472a85f108c2f5942eadef07cc0fa8c0e8e67069c39956f3a3be50cab78c41f075e33048fc929aa5bb10bc22a92dca96b184cb7854598e7251628b8c19b25b1442e1ea94b486130c248859170a687183c9a156eb885e114c1929786a8df1154a3756a588aa4f1a7cac4491f2958962269624ad3f0554b4f540f88b25e2a96fc35710850c4e21082c506b60d3ca0742799bee4b7c23286cb04f20c8c1895361868a581a406c1bf2b850b8e118936104d109e613c92df05c60f9c40690b89bf334cc1d78d3e901b030c6c783af1b690b8e96f8279101a356c0618d8f25be0fa443a91c503b621dc8e78cc11be616646f74279a5be119436596a725be11940d180c3021e0cdc21b96a51bf234cc13c82e29bf31194087833708861064236887510ee47248e78df919823324bc18d5a9bf34714a92924f198237e46b056a58186363c1da8bf0ad47107c3d0569da99a5c6ab1fd2ff2e5a00aa950c6ad2541540e0ad9502ac730ab42108842a76310c49d8563186760ec4b7944f189e24d4a3d1c4250f455826320867f00e1581e1e895caabbb182cb1c95dcac0b075ca8155e58b4214d296fd2df1b9905d622c8271089e180cae5817507454b7e96f831285c7030c1715583a39e1e741aad23510860d5416749838dae10a48e78983249316fc3d0510ba4561b14bb44983855a10a491a8843069e588a23fc3e308fd0c4e321965321e107661da9631244d068e18981a32f1e076488589830dfa560c20f960b0646030c924937f01be5794b529601075e5b546cb5601adaa36faaf2d637083e11ac43a88772392473cb5187a1212a42843c687012139560eb058323018635fc62b8cb91b461bf4223833b08c24dfc9128dd704be57e40cd881d103e5a2c42e838caa630cec21e97552a620e3a885c313034647d40ec498383b248fc0d14361a3965d5216ec3cf2b3d07660ec8c6684c70f441d141d98186363cbc781d90626098c1b0910b2c76105c1f382dc86c3105c1b0963b130611b21b0cd4b17c232e42f68361244d07660618d8f034618540ec91e90626098c20b978f07ce3734b1682dd88da21dc40891cf2d16425416e9533a0da1ba6bbb91fa83b3098c1fc83fb2f1e068c37483f90346185490e81891216037c18984172f1e0b0c0ec962d2dd621dc40891cf2e7255547e980b9017608c42f691fb2d4247ac8af81510daa1b4c3948bc3130e09820ecd21d031207cc6a58da317c217b419d844525ce489c40781d910d20bf4b0346e986f2242c06f87a50eba0f44b0983a30dca097ca9986e92bca0ed45e155339a960c14374968b109d528e0f4921ca7fb0ebca99426384c6319a9c4d09b25df14344855247849e0a82131d10b04c60c4c0618d8f1ab610fc20e846d10ee473c408887503e655548fd91eb27fa5a82887c3d12129442ebc78dcc9eff560c1764a9982aa05f48014361818635fcbb983611ba5260e43a8877239220446ad94a319920394b47821f1be616ec2cd922717e1234e011801d02191f7e22e86110eca1bc43e046bb87ea0ce4977830084c75e3c06182630d7630fc62b8c0f2c1258ec20f846d239a21dc30091cf18e233042cc8c6c8d771f7cbc7810f04c60c4c0d187a5018610ac4698ca11a6635fc6b980e50896) (ReplayFast.packedGroup 6 0x3adc72d8edf0d423baa559c5d50bb612442ca840f08120e843ca8a71155e2acc3a28eeb1d8e0df4734583f8c62393e23d87ca9c7739449878f3c9ae360d471d8e591d76391476283810aee0d746b84e3b86fe393c7338e3b1cbe198c1ae871111e64ce2727d32d107222cc72785771e2a4c3c7244e4f86fe4c346b8874f0e52393a41bc0a7106d1fde34287f6b07b0a4473d583b8a0e3bda785cf0b0992133c7784f0b9e16131477b58398eee3c6a470c6ad0b261db2273c4e70b1607a447058378f321e5c11b848f0d0a1972c1ac68f0d223aea79fc7831e7d60ce7878efb098e3862c18c62b0afd60be33284c5260960b6218820cb05701a42bb84b68b1f0d742c758298882106419d846723f621d2c13c15712125c9a1f5c43f08da0fac18358258dde1f5ac0fc52d01ca607ac11c4410bfa49c2c10c4290dae55f237cc7950df1607e2fe85e52cd560762fe957cb03721f4c0cc87311d15d7e231975eb02f055cb929815a46e56d2364c4570d91604e30484552439604601e866f049120a641493ec8d4b1bbc352580f80da0292c06c03301151df63ba877d2171602e0208248b013118c90e5807acfa46aaa6bc4430bfe535ca4a5805a8aa524a36ec5fd0c3e1b74acd5803865a120a23fc43108fd600621697c308f956962fd95a4afff149c2968b68ab23006cac8534388aa4d0a943c4190dae4a1abfec18d088e5d6ab10c43304965882bfdd72526760872bfcd227267656c2ba0c33b2e815cdeb9b83e8afef0cbc21793c0afeb107c36b94772cbd5fce92c8620a5b70ab496d9482a93333043979498afe3108c10157ef889e0882bf6c8f70e9d5c0e43f83e8a3830f248e056d1878e5c0a424c44710911cce1e78732ac9b0f6cb68555d8bca5932a96c4352ab93be601e8ef88deb108ca9645478692151a15fc6f5057d20ce0358832ab5b113cad65457aec6515aa83c60b2a0d5436301950ca70701d49c1557d8bca55f2a64c07d29915f6e20e97daaaef03ec09e46758cea55da3e8c5fb0fa21872bf5c58b2f955fa6221843f087a3502bf3c4290f3d5f962138204aaf755ec30e57e3a4d23252bf0c17304ae0db2befc41f26c95f762db85a5097d5b6e1ef96daafb74dbc10241a982ce06a2becc5fb0bfa17e466a57d78bca1872beac56306e158660729618afa717ec2fe8b26afa31104ad857cf9022555405b843305e6102ca3151c3a8c6555420591c2a52f110494b57cd8c16148ab4dc0e52d355f2e03e84bea49b493430f57c98d6219727c6cf8b098a3e328add155098e456aba5d74b09495f1e2fd9270af8b190425f5455a8aa247aad2d5a50c3d5f0e20183f906dd5f06310925907d15efe010801301ad15be39c856eaf6b08dcbda57bd8baa177428c52c9885a4b22bddc08703bd57ee0fc95faaf733dc445b9088af6f107410257b584760bbabd9c5e31b91525620f9494af63017c9bb5675acea4ba20d4c54503515ebe0d99718af5b22c425188630d020dcabd5c6750cf20dbabcdd79b09495ea633b84a8a8eb092c1ee82a887271124a3a8392af4f110cb2757a5a47a0a92bd1c5e70bc6318abd0c5fb08865e7e20f9278ae970154ba555a78bf6569abcec78306e55e6e21a8177009e0832bc9c4352c960dc41b782372d015e3e20f953caf170624bad577788965d6a9b8c23726e1583611b960c86830cfc22e83a083530d040d442d58bfa0b5410d5771888211b2008c011001e0432bb5c6112c26118c9af921cac3f10ccb0f566580965992b06c239053d3eee83682cb21613d067dd8f412c1a3f1abb4c19b2eb558360888f709e83044c08a8f40a49b493410e4fbb9fd23eec08b8f429fc33f84b06909aaeb717f416a821ca75b1e5419f93acae9b05cc0b392feae9710cc02780532c4158ae84d962b1ed15cf625f864d0a915c4621a81f72c8f4854b238414adf347e41f4564f883e593cb7355678496559ab50c5fd088259ae30f924d043d585621a81f70ca65854b13561988965502a87c5fd0882543a294c0870a52135a2bcc5f90af1547600c9618a4bb47148e482b7064e116492e55098be650a2a54c331013a04dc286813ea92f03eca8e53b18036003c0c2523b81f6547a8fdc44b03ea59aa424c60103360882169c2d31092520a5bcc09d2a111eb630191c9238a213410e87ad06060624a4b4b0388b656aa42dc4430882335a3d1c0fb12150e661fc87bc8723112cad84309885620448e795552d4202dcba5425590160c24308923f02922d0c12a94a916b62d4422b8399164a2c4cbc98b35055a108c0fa8445067617b436b88692962203c48387a306be47ea12ac61129522d6c5a88255072207960f293b084ab25244a286111fd61bc422b87bd07622c0c12a934487232d44589861129522d6c1f1923f168625244a2861108ae1ef439e8feb0de20c7c9a28b7907222c0c12ad76b04aa5b621c8c1f3088a0cec0c8839110b658e491d8b3486130f8c18455a98c261154ad443098612120ab35d1c910b221a410c82fb07195986377860303ea0cec2249639055a246440e884f0f5a08741c58302ac03488c901549184e25242962d21f0f410c261f18149066a4b14592832f06522d440a48b7b168611343778b350dae0c244c1891929854b161f1845502920cd4197832916a2052459a8b43055a2dec22686ef08421b5c18489831232))))) (q (q (q (ReplayFast.packedGroup 6 0x13660359837307a387c33185db27ea152c2b28e0306ba136471080910e2223ca2edc06b098213ac4668e171c421c143538e1c89b31a9c26c4497b06e60f435a82a7092e385435484d99c5e387224bd83d0d6a0a9c1dd98371566125c75d8f1100ba19843808f130d4e3c6446684c127ea15942b18e490a423c5224bd8370d0a123c3cc85dd082617542e6823725421aa424b8f3b0e0243ba24bd8370d52125c7998ec30cc2017446684c127ea1fdc2b18e4d0a423ce224bc4970e021c1469b8f2109b24fd43fb85631c96148479a43bbb07a0eec76e98370d663b7c35186a9054e176c77146b387763b74c1b86b30d723b8a359c3bb1dba60dcc1e8e111d6e017435a84cd0d660a9a017c02f022e022a359c68915663b949be932687773adc1dd8edf0d663b8cc1e8e1100ba4dda359c2931d951a863cc87950dfe12d617c891687771e643cb823709220eec771867929bd0eee75b8237011260f4708805d07763bac24886b5054e12d435485db9dce1c045598ee4896b199434d983d1c22121c02e82310f321e5c3ca82370cba19fc3418ee51dd2503438888d911ae4cfc8f186c104d63b9c17c86fe877712443cc85dd0f2e104c2ea85cd0f2a4d7c2c986ad254213043b6865f0d7a0de41368ee2811360f43cb84090f2a103c1d088b7052602247088eb71dc6396c34885db1dd61a843598edd274212d41dd8ede896b1a4402e88d711ba478c94787ef267212d40c88dae8d6760dc3538ee700aa0a4c77187051dc21c04aa78ee48d43134c2668edd1dbe1ab4c1b45dbb07a02247088eb700ba396c45b82931dc61004207931f1076478c3f788d70bb61a8426084d3099a3b7476f87f726025f549fa46a1aab63ba4a938e4700624fc22edc8b70526022477182e10bb61c1c77245db916e0a4c0448ee31d6e396c98f8835110660f470882e105be3b9471483970d4213342ed8ede8d431cf4c2085db91aa1c047734397805e1984aa14089916e0a4cc1e87990f2e08dc1cb873d0d42176c75f8e6100ba4b2c0ea883510761fbc6b88efb090e00d40468089306613442488f1f118a0d347028e2b049e1acc32e4e2b8d3608c4a79825d1e56197c33f87111e4e4cfc36085071e5138160268e2b0222142471c4d7185263afc965883b0fde075439e98370d664c041a688c48d670a4c75f805d05be38ac01780890222045c71c8f1f0a12143435945db916e176c3808ab31d3534de75e8eb92afe3aea2edc397116e1a84207840907421a3455985db1d82396476186610e0e016c0ea8d710d6e235c46e928f0fde22d46d78d369ae3134c2668d3791aa3aea2edcab30d1a017404891e311ae176c7328e63264e1c1c26984cd11aa397a559c7991a6d176e02e809123c6235c41d87ef0d1a0754462834d0bb62334046941b264e197c016825d05c20b7c71645db83aa23141a6805d012220ec3f78daf0982135426685db11aa3bfc9fa87f70ac639349878f3891ab1aa4c1b983a8bb71cf42ea85db0b2a3bc49fa854b0aca158c6b846a1852660f470c8e0d1c0a1a445598e2f1c3a1aa470a86a10aee2352717c7990e02386c69bc2e12e112ace98f91e311ae60f43cc8797046e60dc7099265305e133c70a8e170922197433f8e1b0e02141c70e4397916e0a4c2078409074260f43cb8795072e2acc1dd8e2095671e5c3ca8ab31d8e0eee35683ba9567017469b86890d5a3cb4734932d03aa20ec8f187ef11ae36bc7828ab309824fd42b285631c7536be26993fa9a6f017424887990f2e1e5411b98370cba197c69b8daf07763c247344daf8f2e1e546d74d378f2e1e5469b8daf87763cb269bc7970f2a134c78283bb8b121db21cbc8b70526103c20483a1307a1e5c3ca83bb306e0e5cc22984330661db4c1a85711a6e13342698ef09a6f60f446a8e14872f3d646d783971c3238349cf8e12872f36bc1cb8d369b5f1e5c3ca8e611cd2397c72e98350eda15c425a9323305d0e5e1be81d51b5e0e5c9968f0e9b5f1e5c3ca88391076201c3f79321011a15c401a876d1e0934de75f8e591d763ae40ea8665282d0eeec1e8f59116e0a4c34483bb1d7e383472c8ebb1d8e13343538ec31a6e1fbc46e939d0ee63b1269bc1d5099a506c0468e27006a3ae438294151d790eee344983d1eb222dc14983bb0d4e3cb47108e691e32133499681d51076478c3f788d71567506c046939d1c5e00c479e82df2a4e39421ddc689307a3d6445b8293081e10241d086b307760df47028e611cbe13349be8d3691ab1304c1e8e191c0a13149868e131c0615949fa43bb8d124d1c8f188d7107249043208293307a1e64c1c8d3715660be419186db0776399c70c8e1d0e02386a1ddc689307a0eec70c93271c350eee320868903aa23546d783ba95671a249a391e311ae20ec3f788392482201c149983d156634da733d83d03aa13341dd9833069a4c026d7c34d005a097269bce051cc213349ce8e6b0ede399a559cab309824e52559c7951a6e2acc70e8f2903aa133499083bd29ae36ba559c7950dde2acc6d74d379a6e2ace3bb8f2f099a388a45bd83d054e1ae411b840f08120e84c1e82a70cf21dec3cc87970baa176cc1b865d092216543c3878b0d7e2accc2198451e36611c2638e5d1dba3c042bb88b6b08f3844702837f0aee29eac22ce211e32131c78258439c1a3aec2638eb8b083) (ReplayFast.packedGroup 6 0x42141449096893f123c00f8017014a04d484b403b8b4e34dc14b84c1003e35c426384c521aa3dcc70090af007602dc098955526a6204440c900d117e244c31091eb06ba235201dc5a71ae2131469b8297098243542638f731c0242bc00f80171f9200ec336935327be02948069033039e050424f88bf0c4218ba24fc54f2d16221424f466d8b4e34dc14b8d71098a131c7b98daf21a9127e8e7854f23d619b424f4e01803e005c0f780a51b5f04d484e4d718b4e124414b90cb21a6134c7b784910eee1e3c3c190d12156433c388866503fe12446b89071052242626b8c4910052005c020835b27da20b4477935b0e624ebc804429789220a5c3c590d2852f35c4263878b1ef61dec3c3879121f643e485c8297051a41fc849971d00824ce48f293ec9ae3123c3c590c69a6f169c56a878b15c312442478ae12176132485f4ae18986133c8654ad58922123c86384c321a52b1e2698fa2918b2314b924aa3878a5eba53fc233046a210a4c4ca25138e1f14afc831f147523ce225981e8c5349a455145a78b4e18a453f88f3155207fc5638989201616dcb90498995aa055c2db8988958f18a453f85a715aa5dcc46a8531155129fe47986b38f9e3a3c748862721bd169e55485a70d65298e216833f0782518a4a4c33104960bc2359cac70c5323cc3108629155222fc2a789488c5323cc55486290c5e188453188be8c5f00a400f8017004a534a314ca7f0d66123c314862f1d0e3a149044a7f891e42f2479caa9085617b44798a7f0b4216c42db85ad15c2262456a85391a6d189e316862724112ace24884930c262aca69bd72702ae2ae640988a70aa52ace07d851a94ff17b453188bf0b42231a531c81114c62522240c42d0901298eae685b712f123ce55488f3129316b455c48f3955217b42a788bf0b62168456388c7918e1872470c44308d523564a480c314c5231e2fc85fd0bee1494248849313da146c07d852d12852316911956c8a9f20448e797250a9e47aa45bc725029e5a323fbc7950c0e48223e7c6311d5618c4312862b1d5a48223ccca7f2ad91ace24790c68d5f016408a84d501151ab602d803303aa0232351c4290dae17943d046898862574224ec04109391a0e215920f2ad919e63a290ee8c73017c9b444b391ae4a3c34784b28063017c01881d70119176e7468e09098e3a1a24dce8d099a38221cbcf0b1df6130c78f4375907a09ba044c08906e90a1602d81d51b5d022611b8089077619fc1cb8281050a3b4c76b8ed10e02141c76c439781120a0414283970935164e388858e86eb0dd474644d9806a4a1224dc0890502126c33f8ed689370dd40448281046e3b3c1ddc7990f2e1244be443978e0e3b4a1bad83d06ea02241408e0e85c31634170437586ea02241428e9486eb0224140868f099a0e5c3428375264e1e6436c8ed6872f017c9bb808905023b32170c7970f2a1abc1cf876c85272364441849a811302241478e7a81130a4c0448e9485271ae411b8679011e0a4c17083bb0f321e5cc1b865d072e1e2c78d43978812103c1cb84c70ef60e8c76d86bf14e20dfc3c58ec8872f1e2c78342e1811260f470c878b1c45023e3cc87970922537a044c3bb011260f435a82a705c2023c7068e1325ea38541cb80631c0238bc28b8e1c892f013416f8413824a4ba21cbd83d25ea385434887970f2a0e5c46b91e301224d1c710837911c10e5ec1e92f51c2a01f433286910b160e5c71088cd098238bc98d8e1c872f4b949af408f85c260f435a82a7011e017c9bb84cd0d1e104c1bac4cd00be4df2047c2e1307a1ad415383bb011208dc0478eb91de201741ba92cb23c6235c24b84d51dee141c77f8701072d125e3488413a64e0e5e5598efc86eb3bc43cb87951e0a0dd42c986ad26be197c3b684c106f209b2047d83d0d6a0a9c33284d3011e220c46c86b728261a2cc1a8ab31d863b0428387071d79023e04483bb011e0e5c269866524c6152c24b87ef11ba1adca0986391d8a104c2c78e44892f02241dd808f072e134c26c84970bb63b1401f8e448bb7134c33287970f2a01741368daf06f2075c4708e4889b3199426992630a9602241dd808f072e0514209805d04da36bc1bc81cf1d1a162cb4c4413828a01443cc85dd082617542e682371d763b1c248935f254216dc1298182872f134c3328409081e1cf434683a30d6e236446b888323c64b2c75d8ec500fa00fc722858b028a079c0e4408f89a6199401a87990f2e1a0c26c868d0d6e236446b88dd1106478c3f792632596152c39d825104960dac3708e451d82075c1cb808d011e389c02c810f25d238d226cc68309a619943cc85dd0f2e104c2ea85cd046e1364248865d25421a2435b88d911ba220c3f79263092e152c1b5873a89b31dcc78c44979d8e394402e81d71b5d0dd63cc85dd082617542e68f051de2124495042e1892e1364266805f05c20dd476287831d910dd6c1b86890f9e4e72170c4d9092e60dcc1e86b5054e0eec04485db0d4e1dccc1b86890802103c359837526020b843518f39280a3932351c4cd0d461c0479a46b3899a60dc344814503ce15949fa84eb0d663c8c79288c70cc638dc03a88328d6713349d288d7273a1c1479c45db892e136426698370d120eec2ed8f3f1e7a1a8e9d3939c8bb713349a644d9892e60f435a82a70776383426c87831c45)) (q (ReplayFast.packedGroup 6 0x24a624884930c26042c28d48c7886248a242ec5e30c392146218847a8d9307bc30dc2d50c5d15f62208361883a11b216ac029003e2a1c16a861508c60d843e28e8486c32a3c16a87a306c1121607c890a86c30b545438ebd1d82397c2f08361118e230c3ff85a70c2e17cc2dc8e19127e242c248848f01be047c040850d09e90d8616a85a10c2a0d8424a84910eb6165475e86170c42232443f801729d21e8c9ef85351d7249a451543618a4a2acc49b42d5950e00a400f84850afa24a416a81c31312278c30d836112dd186e30889e30bfa1e5424884930d9220848e4885110ea22f430d851b0a32037c07e86e51266217453783eb144924ce52783eb144121761d8885d08325d521b0c96912c626041d7841906c257e216ac2d529fd173ebe891cb2a790e6e1e894e085ab185c5438029003e0b540e2875d08ba1214248848f0f1e1e2c1d2840d073639442dc439b8f2a184490485f30b4d0b5624a84910eba18342ca8929150e16643c5878f0b4215f424289330f2a1174b058617002e00a40c189510312191c2f282d50bea173c1068e5b073604c4099825d053d2546248848f241211bc74989a68b9f195401285cf0bea105472d82c092671254248860d0b2a06243ca849307fe161c2f082d50a4a188445e91c913c6188c54742d58922124c28d893301be0b544ee493395c2124424790bd2192131486a4929950e1e5430b8029003e124c49983ff086a24a41e38e3b038a16642fa858692532a1c499843512a200a400f81c3131226b4494495180762542499ca871266274c4d6897893a71954014801f004a11743ae83c71c7649b419f81c50b321e0c1b8836f2ab238349d649ad950e12142488029003e123c0e189890d6618443c589d3135a40bc81684c52065274e2488493091e14c427a851b02463ef4817902d206636ac81849ad94e220544ee493387ba24ca4c4c491092a26b2499ca870afa24cc21d845d12f2262442e49ad8c1a1d6c2ca498993122bb44e949898bfa255e2f2979e92672a1c014801f063e071471d857d247e24cc4b78957130225a44ae95f91287472c9344933863e2a1c014801f038a38ec494c6b3207921764ec8a6f102b1794bfe46b38d6629ec0c789d28d9349d4494844114dd15f600f8a8700521f1422b831f038a53ec2be895713a61acc81e457d8f8a48fca7d8457063e2a1c364857d088e3992364c98112d216f60cd903c8afb17f430886c90e7a1f1422b831f1252207c8e4885d0fc622f48858815031e15f42de861c902b29ecb188a5a8c37149440a861a925349d4ad88a7a902b17844d681f72411121654389e30bfa3b343088aaf1d96115c3e294ab102a1b2418f850d0e7a26242258ed9125224cc4a19275031a12148e485bd24b526263088ecb0d921cf43e2923f08ae0c7c40a8ecd13c617f4543898912ba28ec51291c9031e111c45e861b0b7a121276ccecd0bfa1e54072844b043e472445e8e312412178430d4ed781ca3f62765cecd1d962a3a766c525155d3b2e76389e29d93179c20e98229d8f179420f98229313115ca7f923f1311231e4638620852f123c14b90c6950f169c54387a31d762a3c4f18ec58bca107c3714ebb88ae3aea761c03b13392a1e2db8617150e14d4557c6110922007c2498025254e1462555c03b13292a1e2db890b1d82143475e89370c22118ca518eb9021628ac2d28aaf0bf216bc5558e5f0bc248748f4818914e2111454395a30e7a57643f188c10c352a1e3e29273150d3b0606e87772c2524de2968527126d3ae6248848f1d723eac2628ebf899a3e6275ec78b0ef6568a75dc7c5299d3ae6248848f22ea2b1c8c44eb7876640aa745d3bd0c353a16bca921c9cd75e54c044e69a4b211aa72fc1f91cbd15beab08e0682f705ec2b74e6788c60c7a732c44b1449398e22597f8935b179c4d64e6188b606b49f44e5f8f2a5cca72ec27107a20a82454d7751152155271cce3922b63e4272dc029002e10dc06795090306083272cc2ad28953946298953e8adf123c24a85f30add393619a94529c4f10b47134e4b88c6546a722c09d03e138ee19f845d2b6d38e67c684cd09a6454271bd0ab1ed613348574e35884a483c6604e2fa3f23302715d59d2b9d38a690882029c4f0cfc1e083709c470cfc1e084510741388622a94ac852f12448698297098a43a270fc3dd28f9387691b86209c3314b449f4e17889a1f4270ac52d0c3d384e45f8e0fa39e3302706c24b04e20b02702c45d2da138062fd94929b5f471456694c313c51fde0fb85f10fed35c6192922e934f00ec4d34a0d8dae283269bc45528152b561eb92c893db5fdc92a485f81220dfc42f83b691ab171c2374885a6e6154a3e7c69930551ace0c6819113d91a8630886c88cdb0cac07e82788c4f17f4223924c8b4f00ec4d6454f88be47520f7c03b0a9e1f3c2d385b103de269c2f8866d09223a34313466d83de1fdc32a864f0922124c24a86050bbe5ef428d86ff062a1a8473a45a783de153c24984951d5a16c44d385f10c0a177a2a7c1f7135907be24881ee807712442d3803b03df07bc2a7849f1d16130c359454f89223a3426282971d29127e3138ad50d6507be2478e87218e3a14313403b891e00ec24890bb0b4e34dc14b90bf0c5e188445f88112e4a13347b684c1217a473c8f5849f03de42a40f4902d261e) (q (ReplayFast.packedGroup 6 0x581ca7e926d03122b9439e95d889231794bd0406980d2124424985188cb3179cae09259003d146630e86210bee149428c46558a5a1882323d3ab117d159e15b83270639123e20c83b508d50d9e307850a852f005c3e582968697181c3dc40298886179437787d0803f10744704017802e00a419981ef0c5e01a41a586c912a20d9c00f85670c8e123c32c4647802e0d9c01483330caa191c06786d907ca4f3a1b3c01700520ccc21786550c8e1fdc06786d9279a0d9a3fbc9290fee245c0f7862f06961b244a8861f117a4714014801700d224cc4fb948328a2271a499c7f7122e07bc317834b0d92254430f88bd238a47240348491092624fc499844b2906087410f898f031e037cbe68ae4927f1fdc48b81ef0c5e0d2c36489510c3e22fc40888bd2392005c01483332b5a263c93a86f5150a46ec5344933a39212442498a4312ba113ca8695b10c1628ea494c7f7122e07bc317834b0d92254430f88bd238a005c4df8995290656b44ce491783de17943174367802e00a419986550c8e033c4288e5b305a1b641b347f7802e00a4034852509224b84a148029092201a4292851d01fa037c24985190c2217dc1a586599556258c76191c705990d2ead48029927e0d2c00b83251cf200a21a5c6c90fee07dc01481ef0c5e386448b86c912a2179430f88bd238a2b34a418a328053005c21780690caa191c014865908a60c9415b86d912661054a9a959d0695245e0f7862f05aa245c0f78e190c5d245e566891712521bbc5194929922e07bc31785e50fae11345194917802e01a486c47f783de18bc29685e512c6193c76146b3885e0cbc90d42c188a20b0234ec5fb2905193e2269824803f005c2179229002e193c00f89ec8acf114c19292248a47424487982ff1fe112562179228891f037c03493cb1d850f0606782ec8077063431340178076005c0f7862f07820b544df43c183de18bc00b89990fee14943704315884e5c9a160c3c127d100961948850802f125419a8329002e0c540148929004a035cc168183086258d42e387f71312148c24786550c9e191c00f865905820e7422a95fb243a16840e4452383de01a42488535025a04cc48b449583de0c5421889290fee01a42488029003e005c24984952976159c29a95a903861acc291869d305a060c2dc83d926ea1652359c60b0b71159e21887f70ace14c44c44567862a10c449487f70052007c00b80250d3a60b40c183d9259211ec22a955e862b10c40fb848f0be64824359939b28821fdc918869d0266005c323825d029e07bc31785e50bee24a43fb85250052007cad4860b120a187c45e88c12392020c2b3897929760c52359c5f308620094b1a45a7889e56c218ac5a70d660c5481c835b204926260348491004a49fcb1a492992521fdc0f789818b6e14d24b7c44d25b525a60fa844f2b1924debbd925a92530cd4034892908a648a41fe94a4925350ac3c583e1013a0cd43278647003e005c15482a704ba4ffc92a4917a4fe48c2447c43127811fde03484910926146430989e3092201a428e80df0926146430881ef0c5e1794aa0844f15991b862fd98208d3b005c012812701ad123e32a86470dc20224248848f141a3c447598efd1e6e1e2c3c787831e4e3b9479a835b27b51a6626484d51f2d186e2f4853902b652622edc1ef0c5d169e4e69275149115be1e580848a9f11243eb450b81f2153a25ad2c5298501a6034861b00d21fdc2d3449f8f8618ca1bac4412cbd0c5635981dc862310fc236406b865e577a034c64f0caa1bfc2858491092601a4302851b062a0c4407e806b003e005c2da85b1014a24fc554852b1d7101ae73c801f002e01ac26085b50f22029414f8089093d01ae2d88aa880d3142c32786550dfe1b94034878b0c5e01ac70c90de80d724a4248849301fa146c2fb83750f22600a034c62f00d201ac70c4397889e1f421bac62f0bca15ba035c50b0926124432a864f0dfe03f428d85f70c5e179449486e5126e1872034c3970caa193c37f850b12520be424885db0eee1e0c3c784b500d2445c8cc918922c21a7403592c306fe0dd4447406985f2124424792f300d245d48c69159222a19941bf858fa8264ac413444b58c9e195437f862f0bca142c49486e50922124c18a851b0bee24dc30c4069896a123c88e910d2226446c33287110b1e405c9bb84af00be01a42b88f83278a410a2edc2f90922463c2ed8917223d176e186913a872f18bc28585270bb625a43e5850b0caa193c37f87770f061e3c1cb848f065244a21cbc4650a16195432786ff09220e5c194912e872f123c248850b1dde0e5c262919922c2465c38886550a16193c37f892905f21244014801f09261a6488b831504e247fca838abf039a15dc82e46998d3200a400f806b04d60dfc41c883b248222cc44683bd0e9e60ac0e78571038a41724b4c491091e46048c784c52335176e2858491091e1e2c8c0918f098e3ebc14e913a8403053c05b82008adf187445e91c5159a1f44a6189808a17142c4b789690a5e18ac248848f155215bc90485db003e005c2da80a48adf12442478e791d260a74248848f0add25a632786550dfe08ac31785250dca25a24c0c44313b125be32786550dfe1b9411585330a4a18bc4b4c9370c41258e01d89be92a317ec2fe89f6926f36bc45e493381121044200832505dd) (ReplayFast.packedGroup 6 0x397e04d824d053d01d603a807d23fd396e36b8b30863b0c74bb1893e9caf006400780d484f31d8413c490992125c92728d56b0439393e19f83c506e139262f4886e9c8f1104b3c969a9c87117c8f74e41888210748db4e29831e5d6a70cc0fb270d384622f80f904493836372851c9c170394b3f449f8c0e127a704c453065246f2012c4530049380ea88811e9b5f14949854aed886217c48208aed08dd36ae3098d8ba3aa5bf448b4d778bf22172012c3e300491d9e010801b14651d8e3b3876308e133aeb20801327bd2bb6c098a5b2bad2b9620f947708d92b862fd8adb8bc61f863f08cc083df0adc18b921303de0bb2081c2b70192040ca6047c78c0e1f1c22b87bc959b1074714801e957f053c40897249567472431147b98c1a1ee2557c443155710642f6915e9553236446b883123c64a340009346915317ac0b088a8951f1bdc3788470950f00cc02e9571268d0b6e16d82eb08292a169f68711104e23d43a74a7b87020df48834a71a09a0dfc81f4a6f82922512534c2e50db525e61ac897894b702b40258016949f475442fc3f90425192e32583c7067e1934320885e94931d74ae44a47a1ba3fc408a8f7882c75c940b19554916b14e42fc857a8fe302343f8955a910f22d42bb88869487049c9744017802e475a344c0170d1128ee00b93429467005cbc94a2b802e587a512c0172c95288600b974c941b005cb2349f7802e5c424f6c0172cc9278e00b968093bb005cb4949d9802e58fa4dcc01713711d9600b87648fbf005c3ef49d3802e5ca24e6c0172d811bee00b86fa8de7005c37944fb802e13ea3acc0170eb126fe00b9288933b005cb6c4995802e5b82084c0170211263e00b92fe927f005cb3346f9802e1be2499c017277124a600b96ba922f005cae848cd802e515a430c0172689217e00b95f08ebf005c3af47eb802e54aa32ec017249518e600b94808bbb005c9c1449b802e4b32238c0170cb900ae00b802a881f1a4402e86670066103c9a38471011a0ec49e4941288e3199c998440f8d22199c9bc43b780ba1fac4b142e18c1a5652157c115255d01fe7568777055e0b8448b899d00fe1ad475680890542103c20483a3011210043ca878306de24fc23886310f9639d47388e811d4e3a84286846504621a444ca837f0e223a741db8a471aea1b9c99f886088e339d43c1840f08120e8c7408ea10bba3a4403c84d51c1204a427393531cae4c3c72042af922e267403f8ead0f061ddc04482af08ca39d47388e811c663a9c4ca806310bd0abe3c1893f0112103c200836f08121ddc1d187951cea39c47408e331d4e3a841188691132a018c1bf8711012235ac5238d75106a5254418933f10ee4fb412182af246a00e445c42e180fe267448b8ead05c2022473a8e711d0238cc3338063119a11c2170c917133a01fc35a808905c20a92238c7771d4d10462f285fb2af50b8648b899d00fe1ad404482a100da020406f8917133a01fc04484010b9a1e54207812926a60db41708e751ce23a042378e410d224a0c1ac88311b1630e46bb88d90bda4e74bd342e18112103c200836d0b9a39c4740846f1c820d6461c8b4b065e11c4675407f9cf60a2448b841109363ab44ce807f0f06263c49482e10c7124a6044840f08020db40f88e57179638240e88e408c73022431c8edf1d623c5478c8e49137e556a31cc93f01124c1446c88d710624a3c31c8e0b1c224a0c70144119d5a245c0448401081e0a2420886b18f060dba208cead122e267420886b10f0601fc0448e8d1ce23a1c4ca93da8d6301fc204840f00a6159425486410d6249ac00d814524aa1ddc1d246b18112073c7468e712b16382224dcead122e267403f86b10512126a358cead122e267403f86b50d6218c449946b18802245c204847b1d5a1e543e545dd9d1a132474844119d5a245c4ce807f0bba1754208830d1e19162629c851b8bd25262208cead122e104428d8ead122e267403f97bc8a3710042048795307d10464ce891704e23ab403f931d122e3ab42ee84010baa10243ca983f0a3501fe20084090f2a103c35888fb2fd616241d2923d00fe0c342ce8e4e87770124252407f8d6a1e0c20788fb0b12102435897eb074a48f403f82390776273435a8089082210243ca97dd0b3a271c154831d01fa02940218928939b022420884090f2a1a1cbee859d138e0aa418e804901fa02924e3c3290f9526fe92f9282935b0ebcbaa4995932a3a024d3c6d719d92676756878b1d2926661d9977c932b0d6c750498f8112263c7578eb506ba390a4c7d2ad06b60d7c7234989aee632fa4bcc1d3178e2e540cd8bce92c70174c06495da53e11a24a8d63910ed24fe04486670cc63ad2499ced31da213247674929811210442009564922f1e3c756449d8082220c418849d0e5e091a470c04500de078c0524825888210742f387f7acfa0812364c3b50b9d18be93491cb2c4918a629692708bb7005c17982ef015a209228cc4572e19124e00b80cb24ad0b568158f6b03a240120f7c0170cfe4aea0bdc0132621005e0f7862f002e2a1c0bd4297878a4f620bdc29702f62aa214bc5b7002d05ee0f78296802f005c2ed40698a5a5f0200bc017151e124400b82d5131e258c2f2841f0dc627dc03488bd119222ac43f862923520fa42368a43150a0eb41da843b14d205ec19f827115b6)))) (q (q (ReplayFast.packedGroup 6 0x177a274c5b509d225ea735c01d004e18247354e91a0fe42e42b4c3590ad13a1e40891cf2d1654ca742c6570c9210dc73ac6d92f6939ce11c8237000e429c84a908120d61e043ba90a32a964292738c6d713852b5e36b899695531b5c37791a694370f9c509c09d2c191b0e36182b48dd3473c40884250dd126de21e843f14451ba6b4586e921fd26ce11c8015003a08dc9a89556932326bc5578ad692d31f0c733492f8882110c4f947f9847208f422d81bf0ec20eaa2c7c267198115a61ad968c89d3257cbb9894c877b055c0ad899e874308dc1d0815b077a40242639006877b3d3c7a68f49098a3d443c887871e960d6c7aa43a1925e267c0439586868306cc9a743218846457a133c91310fe123a08cc11907620ebc4b5411992be0ecc5254091802a009c11e823706de0db439c817e800f043c11c8015003a08f411b802306f2001c1e880910e4a0d0427483a102320dbc5198373085a034c0f18fbf1f82029433784c11f860a7419b8fc905f21a442c7411984720f4411e84e907420ef41a08081000e27fc13395252b3e0c842b481190ff648d44ff8a1b143d15a61e883bd09d2001c1a0808113fe08ac1334321803a009c06f890484cf08e411e83a103120e8c11d89c904ce15a406f83210dfa05d453245699eba0b3410d8a650c021dac52c4267939208f450f8267055a112c08c963d0ff113a61de83410102024439283d1000e08dc22e845b08b25f0c53289c904ce287c7ae9624877b02441e88007021e005411b802301ae3efc1ad8fc486830f44087823704720a7c152823d077a0cdc22c8340877b08e411e845106831dec1d1409187a2043c11c82370682114422c83bd09d20f44048810f0ad115b600a802301ad15a611c80150ee64f7c1d344e9821e0d04228845907a21afc19b9556877b0cdc14f4341812208e41e8823d0ee60e8a048d0a3004600541e8801d021e001c7e680d314663a8404890b5066e08dc83d8ea11d3e195c324823b047a116420a86db041243b480883590dae27fa133c9c901ca287a120c8750b764cda0c2c9ff12b205544cb409183ee3a12003c007012208dcab483d11f75001e1e88091021e001c4fd818508b6270c469820b81ca3f8a0c2c00704720244841823720da195c324823d06f20e8c1d08185104e478c99c90ab26be1b6c4b4418580724a34117866f215e1dc485a4007846e024483682392106195c324823d06f20be422c95cb0746001c41a8831048a1b6c8584007a67209a413390ab0d22001c9af90af09d23daa048d569030a0eb411c823d0122567c4e1820b0746114422e84591406287431789fa84170eb411c8091046e082c05196fa841706141d68239047a0244acf89c30ec2284c300810f046e082c834908d048a20b4920824113f6234c7ef4241847239cc73a83ad047a567c4e181cf0ca2192432d837908b2572c49983bd0312105c22096790439082e00e8651075a06140488761097e08e411e959f138608ec1bc820b08b2090406f83210dfa05d450e4241875a08f40c2837904720244acf801d0ca21d8425f820b2b96062417c89c3142618040e782370436472443a8241267209a413390710d22000486592670ee2433a120c649002a0de441a8839106249041de834100720914ac2824127da430480790ed0ada12a21a0c2371cde11647389215082e5dc2105c9c3021e08dc4fd88d301ca3fb47f38fdd2a8a4ce2048c185075a043c11c8015003a08dc1bc89590416029450282a5010e3dd47b28f67048a209c8f193391ede23e4a928569138608e47b383ad047a0e8c7bc8459012227ec46980e91e85082e0c283ad047208f410583a30876117422d8459143a270c4db89fa84170614105834112d327ec26086570ca208e411b83790eba1afc50e86ff0dde43ac83c908f21c619ac3488aa90d6d0d061d683290d7e555a105c73d12b208e450183b513fe38143b08a1d29ae284a0c2c3ad030a082c1a0467ba13e13ce165906a86a339bc1658e9886830d0405e823b047a0d4420a89a912ea10d42188a53076a2a2a1a8c1f713510d0632b8649046e39c436d82cb1d35082e05b810f0472005400e823708a2116c22c88d3066e0a7caab962f09e602920c2c0bd075a08e411e959f1d0e26440c2820b2e320d0497d8451137a266c31789a4841702f411c823d2b3e2644087823704160db41b781e32c1a0a941a8877107450d462288459066d082e05e823907f2082c70289bc830b3a1c05e83ad047208f4acf8991133e061433d818903c606cc4d9860106a20e8c39e89690eba26f24b4c991089e5aca1a8c67b031210844c881f5021e10ec22c821d11a6266c40e80e5055a210c1a88fd68cf710844c883ad021e08e411e823707424bec22e88d3133626f407282ad1fba0d3c4b441859d0e0eb400a80270cf607c42d781848cf73a1c05e899f1d2208dc11c83ad054a583411e959f1322195c0c481b31366180474982cb1d2a3ddc33d8f749d2b1ad44c88111022e086c41087e50e1d3a4e05e8991021e007411b80231eca04447ee821b021a4724194887506ea2692748c23704720eb411e959f021e0074011835b06ba3d9480081111fba04340f395ca9d0f3a1c05b94eb297a3a36529872f15693a1e05b94bd0c92196ca75873b0cae08dc83d82cb0db643b2742c45108624852732c3af28e5) (q (ReplayFast.packedGroup 6 0x2822480c237130a240245bca2f13be039449d478d887e5fd23b9c433116d0e6622097f482ff1e344c887c30c0e16d40bf8399140105fe00a8027046e16d42d4817f0ee528060488015004e08f411b85a90f1255e23b9c77f0ee60dca4d9c3c32be51e363c68ac893431c9443b8abf06e524062f697f5120222da3c6c9a90f1a0eb44c88237130b26143928373029e5c944cfc81110ee52524c2c5ed2f4d22de11e823710670dbc45b836c8f1b26a4419878c920310cc50e483393220f7c4c8823710662b223c6c9910ca2196c3c6876d078e2b244c889a9046e20ce221841d0bda24023c6c99107ba009c00e89910f1a07244d4841d046e0244219883314f22b8c2f6843d12032b74a2d8acc906720cc540965d131520ce221841d08d621d48e29433140220b636b86828f1b08e41e384e9074d0c6e43a91c9238a0c6a3c2c0fb12091dc61ee899089e75c7487d435993221f2a0f1c6d12d4505f636b8a008083192400a801d046e05f40e783e71426555cb0686bf03c60d34b6d84a900824d4c1b942c7802a008c06989a112625b4c5004041847208dc3c08771221243f4893914f225a0dfc338804127cd078e0be83e72aae078c3ba90a683c705f41f38a132aae583411c82c703c60e9c50f8e7312610b1e0be83e72aae583416381cf03d20d620bed0a709e606140be42c78f1e1e2caab417d82fa428a0c2c7810f0a555a0bec49d0906009c00a817d20060ef42a581851cf208dc8358e771cf628d4337835f1df2267c41688ef0e6255a43898439213e19ec90a82c72aaa10ec40b44f3893a120c32b864904720f74048955707f21b6c84a90a7213e1dd493686d71201137633d84f31f95127600a801d004612741ee95571cd628ca24ec239002a007401382371d1a26144d990a72102428c83587790f1a19bc85282a3213a0294260955b11b2235c24e91e3212e4c7c26e9029106642624c2c991140a261452f83b5221e264452f8985076a286451a8a7d14520cec5328a3d1d625d5473b8950940b28d47578a0512e913ce2798fc29d6310f421f8a7114ca288a502c3b50cae192411c82370db63ac4aab82a307a20284b088a01140a5d5429397f29d631e443c590b89d5f27fcab4961086c7163c1f783629d430cec1b14e9f847208f422e82629d1b1e24aab8e6b8f02429a574c5e52dcd2b76bae846a8a5f07e42974a7b883a4dbcb95431b859a0c6ca614a71888210f44e74a65847208ec22f8e8c946b106420d89fe9453297c53e89852c6e27bc20c848f06761b240c6977d10ea2b74574875b23f64d8c51e4959855a1bbc1c2494d8efe568a35ac5e52c9d14be3ca846324290ef61de894d12f50ef61de852f14ad0d668938239046e413c88490fd2036019c1be8359007a4a04933914f0ee2453208cc1190d69240650189590766280235aca4514d60ed44b24483847a08dc24183f90d6a0f641b789011cd5287e50f8a2914e24112514c38b14f6440a50fd12514f641324b7c4290dae149cabe46b5943e07d44b7848308a6114422b843b0cae19444c883e30dfe555c35a86bf14ca3a7c4fd8a3d1452179451a4a6595d229947508a1c9d3f555c377914b0f02452274ec5e52fcd28d629386d723a125be74e848308a6114422b843b12de287c0fa85fd146a299450e8a8114821094156833b10862074a30927513153a4e2fe969a946b287c4b78483146a518422884531446115400e80270386256c0c6903c946b3a7450f85fd2906287c4b7848308a2247c4118a35148a5184b6e895e946b120c2288a73123e208c48c81f5090610ec19d963928c25b744ac4a1f9d3a120c229845108ae11544e489f3139e17ec4e289f31386195c32886490db61bfc74986ef0dae3cc24b7c48308a6115c22a86570ca2192496986db12de270c4f98a35138925be50486570c921b6c328848325a63a74229845712de299450f8a358dae54024b7c4290bfa07d4241845308a2115c21d872f1d423a7c51a8a75067625ba750c4291502290419d86a3055a4a7274fc6570c921b6c328848325a6114c2288e9f0dae54045114e9f8bfa07d424184531d261a8c48391c52866166451b4e9d9322120c229845108ae115450c8ae913de29f451e966114bd3a4e19d842512dd39ae1ea9556932f1b5c504448387c639ac23d8417085a10c474989ff2aae120c4cb8239047a08dc3e487c50eea286450e83a3140211242fd85ed1d0e246445f87ab1d2b1c0c30f4e938dae39aa746c0f9062d39ae1f186572aae553484f4a91847608f42178e79082925364af81611299294632b8649047608dcb2b86d905e926be3e4880a932316d43248015004e196c52985a90e76060c4c8897502b62ad24c8ce8d202114be0aa89ae89d308e400e8027047a0714b8781c888031e143c093708743043c1d086050be216740fb85b5002a009c32d85a9030623442a4846f080210dc05885de87430e842d485b51cd6009c00a817d09d226441de90148743043c29780270b6a00540be86510c92007432d85a90b3a16c439d84e9097e02942548991077a0e84808872f14a12646548899114ad14be2da810f002a0074011852f0b62029406a8f41247e0432297c5b50c0e16a4324865b0f2a009c00a810f0cae08ec00e8237004614bc91f86d901aa02944699787066e0bd41fc83ff063e1efc2a485010c56) (ReplayFast.packedGroup 6 0x582218dc4292c450bf61e3892885c75104bcd426f8ce619d2124c3df28b1090e11e89948447115c3e2831e839b39a430e4143847608f43ca8457082904b621b83c0822b0c6ca9e4067887e119417c8067022a56ac11d8ead1d5608f420a90a7046e41fc23286510c92196c19b8a2b086e264452989a90c7e29ba08ac23921263aac75686570ca208ec00e8027047a019c20a811521ea1bfc18f94ff039a40f409689e9139e06441be87f512a504b60968601157504b620f926910ea472411c90931d5210fc10f82fb10d20e0c53941158472424c32b8649003a008c17f90a71fe6043409690df0e0629a4878406780060be404586e5003a009c033898b08c6117417089d514d62a540e685bc80cf08e4849808b00060bfc7f986ef05fa3aa4372843b003a009c20f926910ea21dc8e48869239e019c81e8219044627cc22e82e10399019e20f808b0472424c34b823720fe019c1c18143268e20d441c88311166045487d8249069e0cf431a871329c6090a08ac7170e95000e11c9093095243ec08a818907164f44001411581161b9408a903d068242e41ca826f05c50e561ca808b003a009c4c5845f11a509be1378a2e868312a487d808b0dca045411c90930d2e08dc83f843b075a0dfc1348835107220c4459800308b611644e28a2714824d7417191c90ae20d0443a874f12b6597c24786350485000e25490fb01161b9408a8a2314d6000c17144a981161b9408a82392126194432d84a906f21db4124858d25cd12a604586e5022a12a44f2898a89530b8c1378761144509be20f8239212610ec17c846108be116400190fb0b1a40f4124837d1502273c8db959a8493022c37286570c921df436c96708007116422f823921260074013873d000613cc1c588d32079000e22c845f083e022c11c90930d2e10ec54089cf000659e49ae40038ae208dc83f82392126019c1378835107220ec4188807116622343a7982b0c6a1c4486990f90972000c4b28599046e41fc324801514ea12a42f4858f218e5fd4c0540038ae2192432d81cf0b36068453a873b000617a41a697f504910b8e11c808b0dca04548498651003a009c32d82e308be11640e6876d207a43ec1c58a79139e063c2bb89652fba434a171c41f011608e4372811521261a5c11b907f148228dc37394d7124608e439e87450e7e288c171845b07a20e9c335866f138a06243ce881b26b91ac63808ae4822b1184231845d05c2288c4e2801d004e07342de8a368117022c87a83f90d6211cc08a84828d63022c11c908f07f2007401386b108c611743d890f314e60dfc1c590b3206e234e1f381c28d631f2c4c883dd046e08f4358408b87f208f411b830f01161ecc3e589910f6f1e3c358430f8cae194422b92d08117195c32886490472022c87490a7061e1bfc22e87b711a61b6c878829b09e605f2469c2392126195c328830f0dfe1edc87d869b08ba118c04590e9046e41fc16188d321e219ac14e829b1ef613cc54348d385ce3f4454c8f7b066208e4469829b1fe613cc08889308117022c85341158cae192473a408b846e41fc11c90930cae194418786ff08ae118c22e87b721f62a647bd80331522022c087833711a60b0c7f9822f022a209c86f93a50a0e434a54cc2391532234c14c8ff309e624c451180e5139d2a6611c86570c920cc414c86db09e605f4878408b846e41fc333805d00662a44aa9808a9523133426a90d30a0e437a2d9c651003a03eca4b85330b6629f625f851c94b326945258015004e2a644b54a579522120a522d1e1298d28a6296845f08c628a251ec41d088217f4764846d022659ba51ac453064a2a42514caa1144e28162fd89149403106431449ef88865f1a4f2c45914d5272650089a8937b110c21f8a409337155c95b498b944e1bbc550495f8bfe24524a2ca6b088a289a480c52d3049082e239820b08ba1f2a105c4730662082c4808945144e24d447989d4928b277c49d852d1d8d240623984610f95082e54d8a7d128a030c52f83af14520c8c4a289ef003a008c0868a3d07ce082a3fcc99b0dde26f2374c6ef2d6118fe21585e5300e0d7cb27417f940608dc18488bf02fe56d454a417f846e0c2445f8877085607fc23583ad0ee6294c1d795b502fe29e21b0c72d0e5218fa0bfc17f0b321fe411c823d06c21d7422e978307a60e8a1b0ca5313521fe4497809108ca08dc1b0887712020f4c3e586e88ff3294c4d482dd08b61fe41de890112be1cf44e4898b0886477470049c9955e1bd4c0a8ae2930b22fcada495f847208f41d183ab075a062400f898b12130554484490190ee204437a8974877b1d7474f417f935205fc4808a57130a0ef44af91ab302e204452c8877117e46a442e8a450bfa1fe44e4498592f6272416e8a45087a1074236887d10e656d42d28a5892f7107422085fd303611b2480d773120225ea16ec239047a0b724bdc5e7077a25ec8d583211022110421e88bf13ca29d4ada87f9159d2406bb9823907ce2404b4583af117e29d41a095b5159d2406bb9841d047208f4480953d2eaa2794acf8a749203107411b8e8710ed05fe04889a914be5dcc5684091935205fc3b88a05132202441fc8a35132208dc3e18985120210f449787f9150128d64c88237063e26145644a13adf2480a4d0c5ed083a11b44d0964e940b167c0bf4a01817a))) (q (ReplayFast.packedGroup 6 0x8ec11b843705e903fe2f28ae481d747248e2935d28f6566a046c10501fe00ac4ee936080bb0a9c02382a080b34e7492f93ec807b018405380ea805f256c873803d218a00bc2698f79055e016485b802f007a43144ad90e7099e437426290d1081e134c7bc805d03d207b481d90132506209c8f193dd21220a24852405d80b242dc01784c1007a43144ad90e7099e437426290d1081e134c7bc8073214a0a2409a909126a6029480980132506209c8f193dd2076162c284890480b3256c873803d218a00bc269822f1ef100be01e90c512b6439c1358f79050e437401787ed11061362017c95b007a09ac02e828709ea43747bc90e7005e0164165402f92b6017401e826b050e13d47bc8293216e431487382852076162c01a90dd0d5e3fc4046802f039e075c7e784e912450a4e4ad803d04d643147bc803521ce0a4c4ad803d214a0edc86293a121cd0a1e02e84e1007a43141358f7912b613bc87340b191aa487202cc0591261017601e90c512b6439c33284b300ba1adc4f490a480bb13b4868803d218a09ac7bc803512b6439c46e87ef00ba13ac86e405d84d63de446b91e309da434425990a500ba14242838287016113b601e90c504d63de44ad97b121cd12ce1358f7912b6439c01e90c5096613b4277d7b121a112ce25990dd007a43141358f79006a256c87387ed11064a12276c4b321ba00f4862826b1ef200d44ad90e709d71abc7f88517059512ce85b803d218a09ac7bc895b21ce13ac46b88dd0966478c86887ef050a40ec28385091fe20164058858b11f513ae01e90c512b6439c33293050d6e4344207c95b21ce1a2c494405d80ba27921dbc95b13d2439a135d0a50cfa09ac157d07d05224292135c95b21ce09ac46c803d245a431213fc1e919d509ae441803d27d64312058d09121e6148c9f24031898e00c202fc8290d5900f602f803d09de3de201ec03d016213b487340b180be13ac01e90dd01621594a00907c816309fc84880b121a21a3c01982af1fe201dc13590a484ff09fc02f84c10102103c83e896309d643741db8a46881f288c348805f098200f485b840f214a41f413f857f1f9e0b7ca9390f7273a235c94784c12586136c868427f8d22017c260827f007915fe02e84c1005e13ac86e427f8fde4ed446e939d21ed09ae05890d10d1e08e402f84c1007a3a9413590f30d560c34140907d006613ac86e82af1fe215fc08781171f9e296c114827f25d915fe019953a84d7017c275857e8163136c02fd3ef007b00f4868805f04d640ec33180b1216e42944ad90e72026199c87b9403261e19f47bc466780be00f486880b1216e256c8739013254a158c7bc93f5099a00c4aba907c80bf00f486880b1216e256c8739013098213bc7bc805f139d09ae135866392b6439c333866320fa273487b426b807a434405890b712b6439c809868120fa4a0c41787ef04d643dc9528f79099a00c2135c0b1216e256c87390130d0241f4941883111b200f4868826b214a500c9ce8f79099201249ef813521b91a0601e90d1016242dc852895b21ce404ca0182911ef100f626d803d12c915fe38290dc807b136c05890b7214a256c8739013007a3de402492a521ee15fc81d930f0cfb0a24848457fa7be5fac09a86a921ba0b2e38290f2807b09ac05890b712b6439c1659091007a103a165c0b1216e404c040895b21ce4a0c41787ef09b63a9475393f711f640ec3569549132a043c52384ff306214d2135c0b1216e42944ad90e720261a3c348868b21a2424487984db05024fdc47d8289061a41f481d85711ef248f4941805b03a205041bc8804816342944ad90e713d242944f29013144641f4058822f1ef20174135804f1f9e1e2487b8ef9104e20bc3f7802f26d643747f893a512a509ae511907d12b6439c0588667202609ac87b87db1df109ae3408563095508be14c90a48163288c83e90a5007a0a647bc403d8982256c873825f00ba133426a90d121ba00f402785071f9e02c441391e3146e09aa058d0131df2091487b867d21dd00f68528ea51d4e5604877803d05860b2c7e78fe502661904a0394cd0162157c2bf84be807b256c8739013007a097c117882723c609ac2838a378a12148a511c28f214927a634889e5850e42424e7d2c7006127362b193f4932b135428490dc92cb22c483e42af89960aba4adc78b21f50ede85283b71f9e02b409293290e0e43ba1dbc0df1d46256c7bc84d5022e1c141db495ba14a01b409484ef0092429414c90b7254a4f7c9a990f720764c3c80949538a124342498c5171fe124a628390f29247296c80948d38eae0d1c1d248b38bd605842aa485f844e08942e3885e8393004c00781c8834305041c081d3034120ee21496f90f410906220965f04825fd241cd8150de920d619382b72839201e20f96788b7b10642de458d878e163216dc08905b51b2620c86c88feb10b471047b1899e2b1a3d6c3b12e810f0622c83c08efb10bcb4b476780261d9a3b6c3c71c7519c6338980a8ecb0d7cc0847178c065fba35dc7c314910d5622687ac862710841aa426185960c4a118c23104c119d6222958e8cd75bf490543ef87de1aea31ac3ef1cf916f61d795308b1f54749e9458d88b2273227dc60b09f513ce21f932e895323c4ba543c1865652421cac41927f90e2e20c8fd2870711743b243418ce6) (q (ReplayFast.packedGroup 6 0x4872003c41913dd000e001823b000e08dc00a812d01a6009c04580230006195c324804114061b6caf340238c2e022c3d187ca803b1d6cb094015802a02440034015800e009c06980031d0a022c501822b144e0ab421480030cae192400a823b003a008c0be879508c60ef44fb82c514d6292c36d833b0dae1a8c76a929c82fb022c49a822b144e0ab455085fb02fa1b5c514417d8c262a8451391d501be262c0a1c44d23b5034e00380d3000608e411e823713221dc421a836f0f0e0a82069c08b153602460018e850081009e06980070122000c742808b0006195c324801d004e1b6c84f83bd093a070c0be89d52ca225aa069c0070116000c11c823714360f9c1508e85045e010473989348123001c0458003047a08dc0488359086a0f740c2836e8123192432b8003000e3a1436d808b0082579c501408b80063a1424140078006001c2418269085e02dcbda86d11cf2050c73d8a57146a022c3cc87f8800f26a40488007083a000c11b846d10ee0c2400180408123269404880030cae192411b80d3134a000c52c83dd0ee5034e50186db0dae19ec3cc409181a602444d280d30006286c4c887710ee60a1a069c003046e05fc50d89a901a62a6c4ea89350bce17f4af1852d1406187c18488be82ff001c0018239046e286c1f382dd054226a40698a9b126a29acaf1877b02fe06bc50f40d3800608e411b83e7054208f4020906b212a39ac85195cf06b6294a003c2af0006001c069843d1d620b1a069c00309060b1400a80231406269453584470892275455084850596034cb6942c5936e2512003c0030906001c1de82c48597000c32b8649002a08dc0118485125a034c36d84dc858b000c1628443125e26f4532894a858b000c49a8aa1089e11344ea8a65144d0abe00182af058a0b2c550844f089a2754a978a2685970b1415782cb077a29aa165c0030876005411d8027088a111c2248a2713aa2a8418e80030472429c84087af071200ba162c00308765d0a157c43b000639ec00189a90ca2192432d823d046e0c248358e7910ee28ac1f4856914a509a6001823b046e4d2c2414119a4ea472c8d440919322536c04840038232000c32b86490db243c419889968233000c19a80030662000c1728269055e04645454269847a08dc1ac84350f6d046600182c50596265c08c826915c90bde17b820c8233046417287c3047a08dc1ac843507ba10041b742c58cae194407d822b0f461f2c37f82c485eb242c3e542e580060cc41728a8b01222b0a172c6170bca1f2c50483bd14e62a2c16bc43d2fe90abe07e82ae858b14cc16241198cae192436c8003025e08ec11b811907fe0bd4712835114110466001833105ae000c0948237132e0b941fc95ab023210e4545809113521f2c15782990596268208cc3f9000604a409a8651003a10d41ac86110142046428e87c10eb612fa08cc003013a0a6411c823d0f5e0e8c08c90b085cb000c0978129021e08e474d92151f96022c84688371fd90b5e19a8002859710fc22089c4858b386400e80270a3a16cc2c58904855f08e411d84612e3d0a4e2fd820a850f02444d28a032bc624d2142c44d120109ae22685e5120109a62f28ac2848b17f4723420b8a5a6082104c5e5248a3302082c4332759019e0c49750800708241918003041208dc033841f135217b45288a2f086649a4529887703b23a1c1f3897480cf09ac545400384d62a2c13582090006082c32486570db2041405b843703ee24ec11e823700ce09144de899128820f741b787252c9e17a455a4245883e1e5429792150876022c236887b0ffe277c51788b72dae46fa105c43703ee1f2c3ca852f04164852033c3230411000e104826b12760a1400180911515000e0a4852d21be000c1918a2711e6275403390f501ba262a033c6570ca24bbc37f4003846e41fc7568eab0472424c32886490cb608f44d480670006485416b8a2b05ca3f4452990f1048a3a4431f8827075a10f48f183e904d221ec348869728cd0a16135820903ee10dc5458067000653da104c26b12760cdc1438209050a0be400a823b003a008c1d080031d5a27da142c20904d60cdc32486570db624ec149841f21e21b5c1424293abde280a104c28703ee09ac19b86490cae1b6c49d8293138e1e542309215082e08245018a9b0dae179429691d30dca4dfc54a85f9304108263ca81f708c2485420b83bd12760a14104822b14e1082636b879503ee118490a823b0046007400a89f7082e08dc83b8e9708da2b9443b85e5239e297c3ce831306be0b1480782091f950a1650c85e50a5a0a12149c287002a0074011899107ba1e0c519428784d60cdc49d828701220a4a143c2870527280caf189a4850f26a4af18a190a5a3b241494285b0460a4a135c26b085e10c4216847708ea192432b86db046e43c436b8ad71d2227fa135c6570ca21924135828706520a140a192150dfe0cbc36d82af138a27cca3289c2855f17542e6893b002a475420996331392265c71642858cae19241428e99065e1b6a142c1f9050e0a12149c22b13850a1e194821704d624ec32b86510c92196c1ce8a2f01ca38c47199214850b0cbc738426b8cb6192432b84550ca2114c1ce8457061e11cc49d832f0db609ac4f989c51552270a135c26b2bde27ea135c0e51ffa3fec37786d7143908be2b694bc820b) (ReplayFast.packedGroup 6 0x51fa333c33f0242261c1d2845b0cc7195c4aa44ef8242261c2fc952d12c21094277896d0ba7110c93c449d8cba116c2f9822523aa06d42e9835b093a194232ec0f32a31195e246848b03ea4efa277c121130e54b44b084250bf21234245845109de25540fa844f1132197448f8911117a1eac31fce950f4113be218840e879717e424684890af218fc3f183f329b10d6632b818f06b2264c0c889a308b652d21acc5710a5e17e432b83cb031e06441ac8667090e123424585e5083e4efc33184ef1d06074c2b28e3c8ccf06244eb8a6d08b64f1a332c419076a198e246848b039a0fcc9df43598862063c0c4835908de17cc29189e686b306240c78359086205e402589e70426115400a43598312063c0c88359273227821acc1890cc60d64b5289e68cc7062400d807900ee198c0c18e2314ed198e24384890aca42ea32dc4db030d195e29785e5091212342fc857b0fc6230430e465181224d222e2c7cb02910e76218845507390f2e1e5852f82422b121e5c3cb0a5e152c2b884ee8b7301ccbe292a289df048424384891d1213bc741452f8bc6197445e8d768a47115400a939a83cb1fd40f243cb8a460f2c4fa812115d617e42f4848d091219242978d7714ce1cf445e88ab0af606240c88a8308b60f1c9f443cb8bd204842468489079627c42fc86491aee272c45e88ab0af606240c8876d13a113be26d85b887970f2cad1873d0bd21924277852f891a12242bc92391aed0f2e3e285e90c92121c24683cb0aa6229445f8d7709df04842778a60879717a43248121091a122424583cb149a298420f85f910ba4efc45e88c907e622ac43f852e879713bc2fc83cb10b913be09080c30f46251a1e5c48d0912122c45e88c91156226c43f857b07e60fb40c4819103a611ac3b68a6c824313bc565865102421f1c22b83cb0efe52821e5c9ab0cca13bc2e286010cae199c1e5818f13190f2e09084ef0b8a195c300866703362a0c22881890cb617ac0f9865107963e041fd86630749199e32d85eb03e615b232bc6010cb617ac0f981210cc61f1a2e2c9e109de2b2c09095d70b623fbc0c3850d0b8a122486444ef8242196c243848d0cca17fc33381f30bd6197445184ef0cae18fc2a9855103121d140a781610e4a604c4e88e27139513be33285ff09dd199e33285ff024226ac1c489e109df113c27785b512ed19463e481208b8b04843e485c50bc236ba2e2c1210f9216c455385252616171432846638e7a18fa328c6650be2198c0908acb0f8e1cf4295863f127a180432846658b3a2af22e2c5f10cc616742e285ff15791716090865b0b3a121c246848b0b8a229c2a986650312604c33389b5132616d40c7894e8ccf196c24684870916171445385510e4a154c0a7812102ae0584333863f0e8a16d44b08e2712cd199e2ce85b512fd199632d859d0cae26d42da815712fd198e0f989aa8cbb123424585ff1135196e2d48ab68c7f1234244863e8ab318942f8939b03ee1e547f785010ab113be0c7821d103e1f8c27746578bfe15b2328d5a913c104860908a8c8adb1234244856c830f242c28b976a824316d4090818712ee26ac2d485b3156d061e4bb85a9156e16743288abd030e2782328d4870b3a2af4a16947114162b2c51881db0bd21b5cbef89188a5f15ec0e9846a89af17a457241218b6a25dc09085b109ae276c0c3859d1559135e49e81210b6a14ac26b8891239227842ce84410a5d048649e86050b6a16c455389770a56021c2d484d702422adc44b80b70b6620044d5811f0be2037c527464b88c608ba00fc87f003d1926243848d19821cbc955463f89c2502226bc4870912021c26b4639831238622eec4a50946003cbe24121810e121c244812109ae224c3fe41878c0213bc0c397d08bb7059416e45d58be210dc8d9840108dd16ce243848d0bd6055c55c972a8b1b0cfca7e457f867e0f14a62456d89c222b42bd45698c1217c4319452f92ee56c455e45238c0207d4246848b1c9222b427744fba87a1712277c48d0912063c2bd44ed867e0f1cbb6812d27d10b6616c80d68633110c156841b12b9045622c82710632045420583ad02e913ae3d085e91be113a66fe8c752ee6366a270c48b091a21ba26ec42b2af91366660851b12221704439885c896701e447c449d86b64ea405a449386465072241c60905ca487223bc6b9049646e4137944305761cd40154475883611a21f8c5fb0bfa3342164c3f105921fda239ce1d2b9911c621b821286971f0c1a5443991c623948e291cf2e9d104e2098439171205845f3443982aa056c62e441398722f2c0ab8d84848f1b14363408da582091a001c0030119103e0018daa8803000c52d43bd80062a3a1dbc0030ec50e86001864a873b000c6c5438980062bb21c1c0030bb50d6e0018492802f000c00b435980061a221a8c0031475023e001808e863b000c510430f800627b217ec00313c50b9600189dc85bb000c4ec42cb800626e2163c00307050b1600187de855f000c4e9428780061632134c0030df508f600186f28477000c27d423980061d6211bc003137d08be001899c8213000c084420f8006263a0e1c003127d061600182fc82ff000c48b417d80062182096c0030ebd034e00187ea8123000c32e408b800618e2020c0030bb900ae0018470804f000c0154023841a083c1fc80158b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349a31bc5e50bfa2dbc10583290c6d0d1e91088be83472dbc1a381a31ab223cc5b741a38f1230343b1832f03451d8e3e287628f13578cbc68c848ee7115c3e294ac8ebf0cfca31434785b61dc43af88bd239258946ac42db992209ac66a41efa4260bb40f7834705b51dc64798d668ec714b42f28753190a17dc21486d71fd61b948e94675885219d23afc5e50eb317ec70a46378bf614b430f88bd23925b7431b8cfe8ea7082c6424675855a19d22acd691045d07963e281e4890750d42f881f70f2a181c7f787c726b214042ac94b90bbd012e2f8904108de012c22d8483015a47ba37fd6ef297a02b416546fb8f8a518200ad6ef23ee52f40b785c901920b2c00a8403029a0b72379c4510792214211cc61104711b6e00985488d8f2044aaa80b72c4108e63de875304711ade1ef96b68d5f10cc125833f10651ab622191b729051a4643b92688d1f10fc938468b80c21a26073863d902218f233dc7c3247d199e22086638bca5fd231ec023085617b4b928205028200dc9f14387889e07d48e491c5070e21a231dc3ad2d5905d619f83c302e918de1e6940e8b670c949ea455387f25082277c81d1232566c9ae873d03120b02270c7c9288d12361ad97968917199cb0940238cc62b2c2468ab7004616cc4bb84ef1c96122a011c023091610ac2d284e08a5f0de445d8a1e89c31384297802312da5c9c0ab85528af3107493d448d8b32122e2bc84ef09c2008c29785e703e612342458abd151a17e444d88bd0c3e49a42968a31090a24f22bcc57912ee008c297887d10e656d455e863b0c7a14bc011887d10e656d433186370cf6152c43b88110bce489c8e791eb0e6223ac47a87490eb600ba33dc57910ee20442708023085619ec549972712d919ee29780230bce15e443b88112e4a053caaa80b7239e10ac3d086d123d61c9433d897d244e480c52a9621141d19ee2bc85b312ed199e28b938a8af321d42778463004614bc2f381f3091a122c44d85f92a3613bc270852f152e1e8c2bc894089df13bc4f0466589b600aa270c4e10a5e008c2f3848d091607cc9df85f90d121992270c665004614bc2f381f30cf6138445f86670c3d19ee33d852e8d1313bc11189ea8d031c9436896208cf717e41118abc8ccf14bcad4852d127913be011852f0bce13ba332cacb0cc714bc2fd80230bce123424581f3277d154e40988a70aa516ce2d980228caf1c94727457b865654e22a1c41d0336180472844db8a865962244d6130a7a18542bd938a890f17fc3914215886e033c10a426784ce5a8a1f9c6d710750fb620f84430bf60d462f2862882430ab40a14023804626ac090852f157a0d442d2897686a32af42f285fb090e1234244848b09de0fcc9df861d07da22fc8e7879f1d063a2426d82e3116239b49f783511c7a0d7c4e544fb82ee083a1f9c3f309f6152c2f285fb091a122c9df8657029e12445268435090e12247418e89041a136ca0343f3951a1794246848b0bf64efc1f6861d117e473c3cf88c910fe0fccad3863d0c7618dc33291a9267a1cc22a9c487091a178c2a94657890e12342f1888510b90d463078487091234dc22a982d015a48741a8804f0b1642ea2bdc5170b2915b621e81cc82e3118c3b596f4824326ac0118121159605c42b68adf04462a722b6c5e50ada2a5c3e284ef03ca27aa2b6c223151905c6090856d158a05c44f087a3127915b6297856d0af305c44f58655117e23248e7887f0d4649a450a91f5147115b63ad93630a4649a4518452390fa146e439865489df123424581f50bfa4efa1acc545036e05a49c941718bfa15e2011c9ab06b2008c0b8852f127a146c54685f9091a122c20f93bf07e618a20b8c121158a05c449e851b0a5a17e4246848b0a4613bc4f04523a736171cc1684870912148c22a91d52dfa06240d280ad0ada009c0278ef30a123bb20b8c16f02e204842bd817102da146c243848d0912122c2fc93bf1d0619ec744457b8af62b4a277c1f51d15008e1ac802329d613bc28dc1210bca2b12277c121158a17e432b86808797069c0d8835a80470d6433380230bc216ec2df85e523ee13ba011c02302ca05b40a78487091a0f2c2a988a311561a040b781210a3615ee27d8a608a3705bc0b2816d029e122445a81890a36154632d885e8797048456989e70cb6198c4858a7715b21d141e54023956e048456285f9091a122434094bd0aa222b42bd8189004613ec4e54551890e123445285510e5e2952340c0cb018a27841658e188ccf199c1ac467b89b61292333c6010242199c8fb85e10cae2b12333c60103ea15e4277c12115a613bc530465b81e6196a331d51f0cba196e07680268a3712344f3851b139515e60fa85788c9311541174579891612342f293be844b117c0e1822489f717a432444ef890e123424585e90e5e13ea1acc12106b2261c4a785e50242261c2fc848d091213bc39e85790fc62304090861d130d13be090898709de196c1e5898c8cb704844c38489091a13bc2bc88ad0bf2121c245886f03ea3c5c781865b12a913be277898d0242261c2fc86670cf6198a33ec4312f2119ee0c493331319199e09089870bf21234244857b0ada1f8c0fa88c112aa18643d1852d124d13be09089870bf2121c24684890e8a259c277897d0c92258421a83c70cce062445a88ad114a154c2a8814f0e4a) (ReplayFast.packedGroup 6 0x473c496cdc9198235e2494c6170a5a249e3e58923abca437a480c0a527be01b411348ef8a4e421a44fc5c908dd20de17682f10ce65092414c52d04111fde1d88ea08fd30d64b7782af0937083c0de80d309361fda38ec5fd0fd23a4a386c3810c4d1bfe00d800f03051ad6028825c8ab3034401345238e3a052c2a44395878e4f62112ce412b35070e20f968b2a79007e45f88c92d16007a058c45f056e10dc36380b1044a070c165971723a902c60d2816501610e161de852283b31bbc1568385120d068e0d185b503b1068e1ca846503450e566f98395034624045b74395845637cc0d18b6f120220a40d18b6f072a179420f88ee872b15640d181d90c2a4ccc8f481890dfe1e945b78837186226c46258c3d24d210fc296839510f61ad407f87110fca19a4369870c8dff118c11786c7886e5e622acc1a316de17940ec85590c2600548f4889f07b6092cbf489a08ab3068c0ec933312161bfc23183df0d8e30c421f86b50e4a156248bcc9f0e5e3332480c5e5083e14b4c118cc691df14b44f78df4906f2dbc6ac926910ee3634b458068871f08c41c7470d906e1bb4346870c8d8f0f7c47784911ace1b1c21e96bf1a791b1e20f86b501fe601c23687250da2053c363887691df107c934843f10ee1ad407f98070e4a1b440a786c691c74c1c45c48cb8dde050a3cdc98108620f943cd84552e92184c11791d502da026cb19982d0b9601343c596df05491df634e921f19810b6e06485c905ba0b2c0a641a385b6068c6e54753864a2b520d1c1d916de1d4c0a487c51bfe068c1f28453085e0c9490d885119a65bac638475383b22dbc3be822b118e14b43a9485590aa22123a9c5e5294e5f643a9861f117a22fc8e491c51022473c46595f52aaa5c94ab691eb1422349c05c80bb0daa1b4c36e82cd11bb4d74a6187110d26038c0a087d91109232e1058c208efb17941f28453085e0c943be921b10a21f14bec88cb11ab488445f8e14919730343b18c72916f20448e144ed886607e419f81ad08b6547cb62831d09d9227e44f8c72916b0f9422a9685115b1f1445d82392e5a08ba455c7750d7a0ef4b0948a18b8e58ca16dc2db1b951dc622a8897045d0b6e5b788a111561dc416d97071ab10b6e16d8cd28ee337fc3b88cd491571f140a48d5911e6331a450c1d916de22ac45086431146260486b48ab8a5a37ca451c6d71a31228635981d8913f31c41428c30912f05b4068982c87ef15a4304846325de1efa0eccbef07ee225c01d81d90cf637d41158443083e11b443a91c52392227c68c8cc704820b34a61959b0312037c412c6e51049227e20f8db31332331a44ec6690e631cc4477885e8f2f1e5c937489787ee225c01d81d90cf6107c6fa8cc713322266bb28db28fd711043f548978456076201ed6af214d008e011803c86c3008c1b041638046058a449c0232bd108c601182308fa7008c3e9400d804600323eec0230fb91f3601187cc8017008c005489180462272442c02311412186011933e90bf008c44f483b8046232a3ecc0230fb120de011930890670ae417241d987ee119401d81d91053190c19b96111a312006220843f19211f7e21b804a83b31f7c2f68d5903b210fc9348d8d2c9e2b9443b87250da22044bdb9725016e053cb1047df96de1f7c4008d591bea18bc66348018d7635646d98cc7087e49a40c68e0a8fbf2dbc3ef8c650be210dc02582132fd202dc2d8841f08da21ec3ff88291bbd1f7e35d87c318ca118c3ca86090be215a4335850312150fde5f7880107ee372a3c4c0872e090fde5b78c6500761f7c3e48833198e0fdc91f8df487ef008c21581f32dd6113c3c4880f10321f9c8e491c512265b74acd94c323d655b434986c10cd21c443a788f7267e08cc11a83f68fbf2dbc632803b1ab21f7cb838833198d1f7e6328df50fbe2dba419c7c90fea16a40c0901502aa055c6c94829810e5d5a400c8011b9600ec41484310f92527a414c82916dd20be19786f29053331c24184310f92511c0e3903d031a34f4b838dc0904b1cf490b481fa80e218c8d64805886a012a400c03b0712372a01dc03b1be51ff62f692268b7f473cb5185bf2529103e21b840e88cf107c21f846710ee5fd436b82ad250e16fe2df83128a371a8c28d89108fef13f4b3b45238ede584a1eac8bf11925a2cb81403b807608ac6ac8b6f07aa372c291926887ab37cc1ea822b00751e26afa8d1887ab00ec3fb878880d70f5403547f783ca2dbc63287dfaf1a578c68c478996de14b46fa8d590bca193a358c44d245500ee6f9803b16de1e242f287df0d6217f43db87f68ff30eccb0d47f796de00ec3c487df0d6217f42f28bdf0a5a187c45e91c924ea582c6d047ed8bfa082a358c5e5196e2e7437e9363247e582c65687790eea0ecc21e90b30d6242ba3f5c43d19591f7e2f2803b16de5f643ef87b716de00ec3c487df2fb217946ec8bdf0a5a082c30f8d09117a0adc19191c92ef65b7422c8da08fbf5f642f28cb719aa107c3edc4430c511e265b785e5198e17f43c487b788821ebe20f86288f1323cc6a44245883e091231bca3d104900ee01d8df283473494af1802518e100ee0d194a7198e17f45b781a300762fe42f2852d041656b45d8403b8346331c5b78637010a0f342f287891b8214b401d47898bca1d8e29695ac8c6f17f45b786370416)) (q (ReplayFast.packedGroup 6 0x46a2469c4af116f5fcc93444af9a8a12bc3d185e5116d12bea9284ae916f193c6e7489f8866219a398c7110e6122360ab8d7a8ba3106c94d449b85e22a7c24d4551811648321acd5251cce1e8c0c340d38c1e0d642a880cb018a196c06982268aa3183c1ac84bd0aa2034c32d80b4897b10d40bb820c895f00140c3961688e72dcc17ac6ef167d02d68ea8405016a293a0d0c7550e6e00aa0c3c5a1030e223417a80050c2e14d4bff84af08e6001432186170f96040499980d30ae21e2c0d042f585ea061c446860b000a185c29a97ff095e17447f0928b07010bd630b82f4830f12f428484b9111a001430b97ff0f9612bc0c38473ad1211ca25ec4b90c2e14d444684bd09720014bff84af1fc25c6cb1740a5883e0732023c2a1054e011c05244af8c86396c89941a1a1aa435c86481a1095d22360028336891306fc3b5848890cf473c433488b8dca5b22441caf51682136459c4867a8da22da41ec6ef1c2d20c602d869c8cc31e2c15344af8cc212ba3f8c0e301c21f623edc3e1054d1f3e33997808ecb1834afe474d97e6332cbfe8db682371884a88811a8d2b1a546f847498682237a34acd9109b22fca33fc60b243a06dc1074655a5ee49fa002c5a1000a1952338c1d51e8d195630b85352ffe426a2cad1eb18d1151632093b28a7b472445e88e885e3509c178449b849659a49064473868658aa038c07106824eca176c2f30cfe0bb2002c32f00090ee629e8544838309ec0e0934e87031ddc2ca4035877243a2002c03516c2001430b852d1245016ec0c891e807f217491b95cc800b00d45b086170f96168429686170a6a1d6c01787a5000a0d3416185710b321e0c3c584a921b6435485e87110d1a1d2447b88310ce2092c8394035806a00fc002834d0ae2185c2cc85a100b614d4bff84a90eee1e0c3c7878b0c42436c85e802f215a435445f87110d1a204423988eb11da23d446c982f0e9e43241c0858b206111ce9ad91ab161d078e21e843f167500fe2cc81e3007e11cc24d45f5888610f465844738bce18dc20e94e90916332a0f1c03f093618dc20e800503c60c442368c8f088610f42968c95191615fc2398b9283c7126c2f3800510ee20448e797b7235602dc0a783dd0496078caf64587887a2ee201fc22b007d160e1ee84b784962682032c52d140900fe002858d096e5fa424d841d08da126c43b88112356473c25b80050b1a0b0c2b886170f96016c26084b921a60194445803f15d112de24d80050b0612dc45f45838b425ffc31044b7902246ac0a7875b2c2612c63aa96490779126e2d086170caa016c3e58035119221fca7492691859122e2fd87da8773131486942df8d7a491a11bc5fb3009070e45f88c910fe070a0d0d0c921aa131426690bd00923dc2064c049262d00162cc800480cb12c4961929100ca424c34a8ff3263a43d202dc6172ffe5cc2002c5a50b42001201fc883106200fc3b290c7280241fa002c0050c2e5ffc49340058b42016c93b80350f1e1e0c3b5802f0ae21e941bc874d11fe219c9ab85e50302032430b97ff0a6a402c81890db215a074c1ae81a1000a0ee4030950e819349dc3c5876b005e15c43d283790e9a23f4446860b2bfa1e542c585830c2e5ffc29a85f51d1e435486485df0d1a144c25b80651fd1016e2d080350c2e1d6c01781812ffe14d486f900b082617d402d878b0f061e3c06490db215a40c41c093e081934c4c252858b27be24ea02dce8f0f2a242cb0993330a26161a01ac599006a24a43d286170ae21d6ca74802f0b4214d4bff903121be1e0c3c5878f21b6435485687110d1a0e043a488ff11fa20f4446932d0f9e422486484bd247a117446983a5058a0d14127855920e63f1c01c8a84806b1684494803529d203240c4861711c2162c02d85352ffe218c8648f71217a188426388bd16be2acc58f40c98b42185c11b84370a6a01d42c5820d23fe032497640358b3200d211bc43708dd00d62d2803481a317f4b354035925200d42d094e9086e185c2c580d10a6a0834064846f00ea4bb48ff40d1806a24a42d08617028a238406884010ab214d4bff807b1fc2437c16f878b0f1e0a92068c1450b161684a74861701a211c429a807523fe494c008849b03050346470805b828a53a473384631d7a08dc0df878f00a222ec1524035925253a43ad860d086e185c2d08535006a5ffc10680d100b6122c25e855925da029449194d11fc21e2c3c7834505be5e9202dc89f0b2900d6494875b0b42183430b85352ffe218c4a5802f2062248c7b890bd0f061e2c3c7803500b6436c86a90ad09a61fc24a5d353097a01b42e8859489370f1c4a54237893608da4a5c45d0ed610dc0fb96ef275a4fa415c81c10372009a4a3c443117a5aac464492992522dcc248892916c116361e3858c89f705a427d4945881657aa1d5c33f07552506221848e927f380c31044a9abb612a249ec7830f1e0dc23bcc76f0ef20dc21b2c08906c924ee7d587b11d7e45d2064c0c9127513660ad84d89277034406940b58b9602d238fc2b706461c7a3f8c1d50fe11c7e21b871e836706cc14b409587b60c8c125809529e1221620c89ac8ab303242ac47418e82221249accc10a5a49122a2c4370b921514238846f01a2060a497c92f117d138e03984e292634714acd91c90c462ba4b51978f0e2219a4423800a925f) (q (ReplayFast.packedGroup 6 0xbce2fe87f884b70ed425c41c18886110466541b98ec211640fb8435078e0e8419f8755072a07043a8802b03720a1cbb6825b004e0dbc15e836484cf061c1b38187007e06dc15b80cf086e0c9c17986d105da0dd42f2953704ce0ecc9068d6e87172dcc28d8d1c86eb10f42208ca8845b11043fc41b780ce06dc0028d0516c2061c10594e90bf6373a0dbc067030e06dc0c38067007e17f4116860f239222f442e854e845b17941768d05037b1a8c8e78808836f0d9c65a41198bca5ff46ce403f807e04640db8005183a061c0de822b181106f62fe837510fa21cc42e859918c506de08c803f030e13dc11585e7000a2c8464091af088610f466596e3195104660c3803f0232117c07c9397045a06240db81bd0912311c1d9838b183a0fa42edc23710ed0e2e62382b7064e022c18b825f241a0e2c61d4489830e046401f80670bb603e49cb84890c8e10f4a748db68c8f179ca7497f51a39122622f80f9045a06f40db8189272e0adc193808b062e097c90694e90911176e248803e823300fc0c381190bb653a463445db89ee53a466544f7883a179c2fe84410c3a0734323975a823300fc2fd84f71812176c08c8c468bb7061c29dc7610cd913de01f841d0bce13dcae0403f80ce31440c3853b0bf600fc2a7c5991b9114eea748dce8a53489c6bc44f78886498225cc3b31add126620d841d183912266e78db70716364211bd1cf0d45019e033822317e617ec11b800515fe09e61058bac846f019c2ed8067030e0d9c5cd85e504462fcc2fd95ad30422eb2033c1870456019c1118279000a2dcc66587ed1a39019e13c80050bf6019c640820b1641019e13c82370bca14b422781f50bf600142b886170dba1f5c06880670c3e1b9437586e701be12b425c88bf1186577444a84f72ffa5d6c437818b0e2a1d3c47b853b0416281c6878861093214a211bc5e5089e122429282372ffd1226370889284f3061c1118279199600941118c690bca17f430e85fd117a22fc8e4881124ea1bd46db8a631b2109e60c38025030e0cb407e848904f2153c2d089548a9f32a460485e50bf6114c30f854f117a22fc37291c9239e159c901896c8913061c229832d01fa17944bb85271012473c1cb86e50ace1224687920311d925de4bb85e50bf6187cad688bd117e47248e7927512da480c62349778bca17ec1e6940f117a18724bad2330d4525b6640927519f525ae58792271699259e6b786f5188d25966049227193925864b08c1c92c70f8c42848e1a9d2061a465c4432cbd05e622c92be82d705e40b586c581de03d401341ef88b207dc21b82b7019e0c9c0f7856685db10dc15b80cf064e484c17686d90d8a54d21cdc1890735205ea74917c8e3b0fe49104695856e0f02244c0fd0911182e0c68447095d0e7615688ca852707cc40b950a830f0e740c3896311c20e7459f80050526337a1cec5e50c1623840c38965107a088c5b9852d0e3a332c22a9759073a037c34a867f2a2602dc25e496591c200140c38223107a2dcc68e95e318d125869138cec91c317940c388e112c2258e1118d5c92c3061c4708bbd2b5232344b197fd12c234e24b1c44f0a6208da4b0d5a9191a17f4491982119be2576217895b866652ea470c5e50f5e061cad488e10446332a470c18704461ebcad497770e9a062422883cd0ec24fa447047af8bca20f22eccd2f244e30b21acc0930279019e2fd861f117a4724305950d0dba4d742ec8066830f1ebc0c383590b42179444589272b821f4445f91cf0e065a8a1acc1870f5e0d642d0892312aa221e2f285fd110e18724aac5271979191e0e9864691db149c62d45db8b4223b22a1c4470a851236009848c88ef05b42ed436987ba11da1b1c3b506c50d961b48364928b10cc4a249538866522202fc03300bd17d622085f48b7300140d144df89be16e23b9c42d0ee5124e15b8492929f11644d9494b864a4b221d0c459074124fe1d798289263107456e492988823942493c5271bc5248e2938d4e91ff107435648fd81be050a476c52717c923ae21f8441191923a621f84430882325245bc43f08862d12449c005166102962f280a4911710fc2218d5c901317f494c47af830e1684395c5271b8912be0aa97fa846f55043e880df1115061e0c38571095e1ebc45b85e511d232346ae85e5046e202434985fd0c3e22f48e49275117e473c2b88599145a355cb5196e70d821cac38888932fd923a65e28b93088617ec40496a10c3e22f445f88c92392473c43f821d00c224c246cc0f105f9234e2f38c2c916f35143d7c5e50c9e1ebc2578187116e332a3d7c7af0b325eca3d7c64f1b9e12be25787af0bfa110446985e50c3e22f446491c910fe08740c48bbd2b76123c69c876d1a5d234e3d784af0bca22de2fe861f110f2324441c87f24d11ebe2578187116e3232257cd450bca061c2578cb5089617f430f88bd117e47248e7821d03121db42cc892c895f179425785fd0c3e22f48e4860f97b649d46ce44af830e32d2244c5312d91061e25788d911a617940c38b3f1aba110c2fd87ae830f234c46c80050c1e118c0c38379037e4e5c93b95fd0ed6122406f858d22da50ec28b8ebd0f06220c8239131226e44e4897893f0e221a3444348e18b321a52443c4cd110d061e46c81871ccd236625780fb272e234c2f287a3177a357469c85fb2b42) (ReplayFast.packedGroup 6 0x96c0c883b10642221443e88730c690c860d185e506422d8442e88c101065eec2d68dc484b736745ab825b00d1142e1f5839703ca00fc0e681a304ce0e5c0e3867d0b2a1f1428583b10d424142285cca916ae1794b0c94a71a710fae1f581cd04ce0e5c01f86170076179442e88bf1192204443f896b0a1614a4485810b0ecd142e2f2885d117e20442fc850b1876545cbc689608a17179442e88c1010620e462381910fee0ec4bdd8c630b5a316a24ec25b0ad907360e687a3072d0736133803f038e0e5c28585950cfa127408c837504b6073233ec191031e32a22cacd6f102a32720e6c5f9083217940e64119823232d2285cdb3198e3634212818d076217f44948dcb093b1f1481e43eb84ce00fc2f283eb10ba22fc40889652ffa259a1f5cdb318ca331c24e8d8c8643372c6bc861b1b91099e01f83970642099c1f5850b0346179442e88bf1192473c43f8595020a5a8c36b88328b2b0c8413383eb0bca00fc2ca83970a16068c42e88bf239e04143a6450ba666197448581b506b612f625e865a89b314b459f43eb8b2a099c1908397007e1d74b0986e509b219f42f2885d117a22fc464884d239e21fc49687f90c2a142c48580df07d61d7a33ec0910c6a22fc46491cf10fe19f43fcc7f90bca5a8a3fcc76707d20ed400189a68ecf1d9c9348d2e8ecf0ed4247843f00d22cfa33ec635117e473c207874c89b3068c6c6809109b237b2133c267067e0c8421a8397007e1d743b68e05078e01ec0e292f90ece5db439a82c48c6b179442e42ed8e7a18d2133c5e5007e0e5c19088950cfa217445f88c9239e21fc3518267193a32d464092690ff20bb4646426790ba22f48e483972c16099a44ac67d1b96331c6c685e5083e11042fe83b5039917666e584f7198d0c861cb8795007e17942ca832110ba22f445f88c92392473c43f85d918a25f4460481f9112a1a8c9348c1d111230b244ac5e510ba232443f8c3b076a0fa22ecc5e5007e0e5c2ca832110ba176445f91cf0c8e1d3445f91cf119221fc901883290c31d744a74833a4d21d74405c94f19bd1d363518d048bb3179401f83970b2a0c8442e88bf1022489c464887f1af249a4b0585d884cf5f441338d44864317946e58c6509ee331c1908d8d0eba584c0828d192fea10fc37e8d58820b0f1c19f81f91066041415d96b50e6a0b1a190cdcb064210fcb058d588b2b53ec1cbc03f072e37d42ca8dcf0bf2107cbeb88bd117e23248e491cf10fe5f44351927b24d2332c68e8db72ce635722cac03f072e37d44058db70bca21743a688bf239e1a8c68e854f0bca217445f91cf0d463474408819118d21654b9295552ada2184392814f016e1b44b108d90901700fc1cb8df50bca217445f8811239e1a8c68e882f18d21654b9292270e4a053c7138d908ff31b241da806916411d7e6ab861b1a5d0e5e2f28397007e1fe442e88bd238a50cc3af880b1132217445e91c5117e473c34e81f90d4612446828d45030a2252405c03f072e1fe442e88bd238a50cc405869d045634e2405c75f072e00fc3fc885d117e473c45e91c50d3a1a8c417822b19bd1d7e01f83970ff2217445e91c5286622fc405875f113312446ce475fa39e20440fc869d0d46124462885291a8a341419f8889086602243af480b807e0e5c3fc885d117a4714a1988bf239e20444058c472aaa480cab6869d016e33ec3688d711a71202e01f83970ff2217445f91cf117a47140fc869d0d460f34405842d0c1e30740c28c2c9017473c351881112c202142ec47f9834656a46e58029045635621cbc5e5072e1fe4164880b092232d2405c2c910ba22f48e2869d191a22fc8e786a3190210dca19948b19511fe62fd803f198e113c4058dcb083e00a4bfa87f91ab2226468c480b807e0e5c663880b2ffa36ca405c45f03450e5e2f2839710160b2442e88bd117e471440891cf286625949018ca90c8e32021cbc5e5007e319466384f7072e372a31fc5fb101e204440c91c5117e244c31f94c2872f10ac1cb84110dde228cb758d58897350cc0c884b89187246c3f19206912b103c496489396ae02f467d45298a523142405cc6905923022328c80b034515062169446893b17f4305417f83221d1490340918cba1274076817f0ca202441fd80cb06b60b942a045618e5e540a1b2c43303f2116c1e3833f28fe55bc1b796c52d6a0d94096856090c30ec4484485d8bf21872020c437019e0102419c1f9020a0f1c12596688d431dfc35047698f8a202a0acc159255d0106999890b03920104106475fa39e20443b44715885e0ccc3e295c48dc349a46a0466d8836106467a45619066158231dd1cf083e2ba43d0863b0399000e38f80030925103e22d840e8c8f10cc307c3c70ebd153e22a853b865e258a25cc7452919122601f81a288bf0cd4379438b8862256a1c3c6e527010b262278e2884cf112c714403f91c200fc5f9803f00ce06e62488bda830f110c0c3841f27460e1c164956c830f21d4b2f403f830e53a401f41b796ae146c67d403f836e00fc0dc8267000a107c2f292790bf60e2a1b3c62916d906e6221843d1b6d00fe03386170f96099c0028643030e00fc0dc81b721e2269c1da96a684cf061ca7481b7030e0d9c133853b0382107c22f85e50bf612241d997f519f51226235887510ee47248e786a312d9117e0e08ccb1b6e)))) (q (q (ReplayFast.packedGroup 6 0x16946f9463589e603d46da82b1290a356a158c33b1b9a0ebc161844103ea107c560810f2de24a6c6f7887510ee21a4158924f127e319c0cb863c81eb3734220841f01ea363cade8433067e0f1463394632d0d03d66e68441083e03d4633846d10ee204431a40f588ba1d7407a4635aeea16bc6f744f39a36190cb2986350f96451c279832b1ab518d668d96530c8613cc6ad96cd21e113ce6e684412fea13ccaae85e9016e53ac6f745d9a3d2547c2fb88fc8b7b0ebc0d48d8e89b7027426d455187b615422cac4370d8e033c106835d02ca1b122b6c331026e08d407bc0f7004d154604a816712a5150e301844d03361d147ca92d7123a0fd4a244529ab56386420281a503560b2c04580f08a27110cb79450b86760ebc8b844fb85a21c3c11f936689b70cc424ece1901f606940d5808b026d06a60d4809489071af412782a885770aeca7a436987be0cc404e8368879f384407c81a50356022c1ae40ef864e09c43998493079e03ba1c6c45d10ad0da61b495de81eb50a406785c729521f02077c0f501de397c0134095864e0adc04a435d813a0cac09b42b382ce05cc0134095812a1542118c42b06760544394835d0e5a210c1c682b304610ede40d95f885730edc26d4235857203c2119c233046a21a223ec42b09690eae215842916fd0dde212842b170501d670c80fb00ea4e0498d91fe81671aec05943758dde12d2189c31310ed0d6607b835886e71f2c1959146864353a49b183770eba190c0f0832b20910c663ae82c4825b116413883d1025a5e22179d5ff2f1d099e39788a8842710d4af0816906b6084a120c43f075e0cec4a885d0844b037c7064205875e0cec18c41cda3be524a0dfc3af0a8504665c38bdd02c22f2201ecbf1007a046432187c92bde2eb208cc7c9135e046496e8b9a82331f2457f811901aa50e40df8bf282332bfc5c5811917e65bac0dfd7071779046610b8aff1fde115ca1c8bbd01ca0cbc217847d1fea5cbc2868f89256a4aca06ac7c70c0e3fbc3ca81f70be2120c9ac85012a0900f65f88bdb01aa00f435d811882c705040b1411982321e8c5cd411997aa10f408c8bad2fea09042f4819b17da16645f7411997aa107ca388b8b0bda06fc3d086d1039a2ef408c9268839b51c45c58bd5064e118430387c329da1ef45f7873d2bf2150c732881d075a5f3c5e641bf922621fc20f9770807b1aec01e81bf175a190c19b9610837f2bfc0df8b9b007a2ef420f8bd5087a11b443b91cf10221f0cad1873d01662e2c2f68203040a55b48f5814f016e02ec05c86d10daa1b4c3929621179a16f40a88729046102ce3e180dd12d217c4059403d837e2e6c3e1803c837f107c5ea843d08da046643a91c92bf2046208dc7c321e103565f98bdb01aa2fc4a4a8875238a046c5ea9433036f16740d1411ba92a21d48e2811b173654941158bef03b62ef208dcaff292a21d48e291c9083e180c8e6862f26ba566ca6180df177a062441240d597b603542218bf128e22eb4bfa85e90b522fb206acbf301aa046c5ed8443083e2fc44b98b8b15fe07cc2f695e3175a5254bd38ae510ea21dc36a86d3238a21344088203040a02e40db8b9b03f206fc5de880d17de17fca6b87ab0d261c440c28891179a210496f41bf88b61bbc0ed87a717de1cf40df93970b2e037c5f683052ee6097c1d58bcc836f107c2f6949510ee204410280b90176080c43a91c52392110c57286d30daa5e9c301822511ba473208dcbdb0886107c5f88b8b0bda5fd45d6811b173650b4a928bbd17de17fc356411b883e180c3569765177903565f88bdb17e62e2c5ea85ed0886107cbfa8bad292a5e9c572887510ee1c9436891c5102250cc101820517de053c05b80d52c422f3208cc59d17dd0356bb9859717d902ce30a84630f2a242c289866a814b1a8c66f40418c2e00fc020803b04ce073412d80b30bca217445f88c9239e21fc8d4874d072e099c0e68617007e010401d825b014a02cc0c880d50bca217445f91cf1182020c464887f23522d8408c83dd086a092c08d938b2a3a0724b7680272c8201ec75e82a482372d8429680df09f6092c1ee85e510ba22fc8e788a51c3e1c9439c92931b921b44b0295ed016e046a08cc3dd03be5eec0408dc50d7e1d3412595df054a0c8c45d40d58c2e00fc020803b04ce073412d80b30322071c08c903d07661e3c81540b38bf236742f297d7083e22fc46491cf10fe5a8c57483110da21c9469c83dd036e0c8c71540a58082096c30b803f0076073413383970bca217445e88bf1192472440891cf10fe127448593332a3a072400b80d5014a17e48d48b6118a2545cab691eb0d023412052c5e51b3a311cb518ae92aaa1b443929621112501060e68267072e00fc12d8321014a10d43ca84630c2a010499996fd121654740e48a2513ee0bf405980dd0ef2584a052c2f30bf204641ba8373076602921b9cca90bca38a2179cdb31b96331c3f5841f05e50c8619085e504b60dcc42e88c910fe22fc8e78811039a46a462895552ada02dc36889490e990dce133825b0642179442e88c910fe22fc8e78811039a36746238ae923561c940a783e9075a0dcc125920319f5127608c867d0c4646a4654432184b60e5c01f8c650f46176212dc1cd0ee60e5a0e6c03f039a068c2fc82670a16096c6b78d790bca107c24e425b8346) (q (ReplayFast.packedGroup 6 0x246448d91cf0fc63a7439282af2c9a08ba157c5a518aa0f7c20183f90492314caec81892ade059e1b88167055d0c06226833f2a3e3984acf80df0e7a097c3d491d9060108466e7816f2bc2171c8f485a52a4610d410897b30346005430b82dd0f960cdc32191471c2a396a16ec8bd238a50cc6ce40678076161c01d82dd00ce125e0208bda80cf0f640208bf30c72019c22a8851085a184cbac921d2dfa040417e982d092e4eec8f840658dae019231ccaef08aa019436b93c316fd176e3518b0885bb0b7401d8587872e56a45ed453fa8662f4a1adc6a317510b761cb85470bce0a1457f40f190be2244436886b277d03b62f38284807700ec0768d2e807700ec3d1803b0b0e03b40788c3b035703ec30995ab1c320fe40d281ab06b6123405a82dc81e314fc6c84097ab56101470c95af01e2025a2c3c5870f4600ea2c3c0ed02e70e5c5e640ed82e600ec162852901e603b42d787a30b0e30c46148c2f186a1d14a19891b0fc618e4aec458787be119430b87cb2b56095c20183f90c8643c44519463130915fe1cb8bbc8a5301045de42c58b4a00fa076d51f078a06b432e80ec82e700ec3d182c5007605cc2bf4257886656ac29484032fc105ce21995ab0a52100c0b982572a8d15fe014854780822fca29fc5fb11fd0b1601d82c50a7e03ce8fb94bd01960314079453f80760b142f295ab07f2100c934887d10e65704634926910ee0f7ca3142c5887e010401482c4896f15dc869445d8e8a50cc1c2c8af2bb10c76485846307be1174117831d2d221adc39a838483c751acb618242835f179c22191ae807700ec0d781e30b722d3469782cf8a5a10fc93941e3807606bc0f18b2b059e2ce20f1c03b035e34bc2968465039610fc1888875238a1a742f292732fea068c7258cf4835f0f7c0d784ed002a14fc0f18015096e2c3a29fc41f0bca16e42fc852d0c52187c347843d117e30a440891cf23562ba40a787251c3d14be21e834f8bce107431441af8a7e151c2f295b9035e2ca40f197f4835f14fcadc8465066e0d3c2a3852d035e068c2fc9273041610f466d41af87be15fc0d7875b003a14bc3728cdb11ce30a22a3c53f083e10fc2f297f51c96068c2fc8629166104167258104869f0f7c1a7453f88ca0cdc30b86ca89e75d24695449d8eae14fa22ec46304721adc0b9864a86a72ddca198b58869f429c48583458f060c86b3a94bc861f1d14a6b41718bf610fc20d9278820b17e40d1403b80822bfc020852d00762edc2488bc502e22e8c2dc81050b0e49ca0b8c491178a1794bfa820b07e610f42fc83ad177205c40d1403b887e14b430b803f24e600ea167c5db24d10b163318bb485370e343729302851f108422580948517180c0cd87450725098621295828483241c42788690c224c0c19d86e5071a368a0d3c45d0eba0f4c0d3973e82b31104934887510ee472410f868b043904e622080a18bda5fd204ac2ad0dae02541a782612821026606f83ee812b52c41a99753059d00ce19a8d8f065600cc04a83312c06594c68d8dcd083e356c445849d055a017e2df887680671e8c01987c504aa00ce04a83310c6a594c019829b0d7a0a2c0ac809880670cc4b298635012a073c02f812f026600cc1478281013211743ae80a11bc2168435040338662594c31a809500be04bc099813901321d748778241058a02843c18f7520ee438487680330d1a0162162d4ff01310906b2990b082730cac335405f80be18d4198829b0d7a0a2c09c815988ba1d74bc482c48273594c04a8099827242c202fc331012a017cb2981cf0641017e3359653012a18d402f81350132184485881390d020e3204cc5311bc1017e3359653012a18d402f80a101260a2404c90b1027211743ae932507460d14078802682730c3c2798d7e8143594c04a80a11b9a0ed46c740a1a2d2458c26a8f9280bf378405085a10c6a594c04a866b0cb609043ae90ef08ba0de40e787a50f0616b4350828104ee04e402f817b25e207142a3861106320e3432f851702b21b14346955111ae23d43a5871121d9017e8588f75206a43b402f90768d8b3ec40eb902282b3043c8b4901d1f2645746c7868d02b11a8615283a707464c041a284f50cf301f40e242418482168433c465ba9fe196a340c50721c23dd426690cc8cf3073c0f081c7206919ae1e8865b812a37346648d5b1b6a063449f8d8e8483330c0fa8d151b1236b46a982411b8d18d619886428bb3051495e417f82fe22bc7ca45c983921b7a187c3b3076a35ca165c09d027d053619993c081e70b2c2e485c7243a089c20180f30cb60c3c0a64097812e0b2a0bfc5ff02fd16f63588918825b0ab40a180df122a0b4c29294e4805704b401542eda38a213443482ed0f4d13ce1d88da2893b11a494d84431ad112160a0815f00450dce30196ce85630ecc28940f58a52025c24e40ed81da027415981f0812b00f404a8cc909b6025466486432ca603d4242837281eb346cb298643012a33246ad82ad0f4637dc3e586ef234e17649958db5292e37ccb218678812b373420f84f3012a37dc3e5860301ea36d41588d8f2b7a10cc63386ad2e16356c6f983270b7a0bca158c0f51b6a0ac46ad8327214d03d607a80ef1ab503d63018dcd083e1ab204ac4f30f2a18d46c780f508c25a5404a40f589e603d46da8dcd1ab649a443a91c92bf2) (ReplayFast.packedGroup 6 0x72c2dc85f90082188c31c85e50c3e22f48e48b9b2bf22f521d5c8072bf102ae0fa861d117a472445f844f0fa2569c166935d14fe1b04349873f0ae622449df80ab10d5072e31181cb008217941d58bdb08825fd45d641cb8ee6072ca2086230afe0eac1a6851f08a60f640208bf307ae0cfca1088bd1aee0e121d5c0411735072e31180410ee600fc5cd8547085a0eac1218bb116fe5c2c0e58ba689db179421584ec86eb010401f83d706e91a06637970b189119c62fa965e8cd71e3c4a646278f8a189a13ac2750d720a9a331c73512650a1e3a882868cb7074c338464f974e50cc5da453f8a7e2f8a128c251147d192e831916703a64082324c4270bce080a31cc52d15fd189e21694ae8c470d34115851f82ce147c02087730bca20f45f945938d4631ea2c3d03d205611e4814451f82ce00ec0208bdb110e2e6a277c6bf05510f5e5ea970b17e50e160208bec85e35ad412582f0858b1e0ca3540ff82ce00ec07f82c5198e0f5c1ba85b90666486422b83850bca17f427788311be90f5e01d816701fe0b14663857f07ae10b468c85e5070e147c05b94bd18c915fe16283748a3f109c156844b03ea480c483890f122221a442587e706720c6cb89820289e725d430e44ef907a31a2276c63f0405121628d8b0687d72c9c60895e319110e1e15688e30d450e16ade85b881ff0b140b3803b198e03fc6e5897b18c903fe22581a31b960dd4ade88a301fd0dd60208bee86e31794b0c8b6085831b5c214837480c3179c22585fd2eb6550430e806101ce22fc8e782c0860f04e40ac42c1a40618f2132c52d1645059e0328d2e814b50cc3a2819b07090196294803b060e0fac032842d07be17946ae85fb014a56f41998c2d10ce4a62052cc8d1aba1794032842d0b7202940b381cb8c1e13ba0b3d70b03962cea052c5b92e16113c30b975b2a821f44ad3818901be1b9439e82c1185247dc4c0938080cb32342fe80a500ca12140b385af06e23382032c5fd014a01940b3844f085617941c3863f2e4a053c13285b72392337445e88ee870f17f4052806502ce0dc6227842b0bfa1794901863f120e5c948e4814f04c9059e673896f0b6e3552032c5fd00b60194a61816709b2545423941678bfa016c03294c32b361a4c227842b03fe17944fc8b290a5a18fc373861f01a26074aaa972502ce1b5401b815306e21fc43a040a58bca13b48fb8d5d089e029429295410fa2037c1c344ed982630d436b84290821121626c80a58bfa179430f88bf239e02921f5c773060d0f2e296809a86e3336caf18b3a860f35147628307007635144748c950bf6255a183c03b0a5232346a2830706e234e2183c4410bfa0c1c3b64371888217942d297691ab1065e22385fd0bca1874bad9541117e065c408863d014e55521a2c16f297a0f2c72243078312201c10e4301af161db216cc5e7088217f445e88bf23922044311821f23561214bdb416380c2058c101426587ae08740c48e4482e7179c2f18c2e815f595405782d882cf22fc45e83d9085a114419f860f284230d204dc19b0c4d01965a2820b19cd013631b8b80807700ec032817302ce019401d82651a5a2ce4ae98d310bf201342178301184e179c04d8d350a5a187c45e91c5286613ca180c0650076059c1328d2d0ee2013601d806502ce099459c8cd9009a578c613404d80ca00ec0b38265009a34b2132c3011a89072e2f285f90a5a187c45e91c51aba50cc69c4173ab5235120b3c0651a5e01942bf877300ca00ec6a2406580ca56a40b94143885e026e3e2946e80cf0994182406582ce019401d80670d6635e2032c16700ce00ec0328b4916560ab404d86152d0a242c5a380df088a1a8c483884d060e1b943e28fea8137019c032816700762d24ae98b6f0bf2115459582ad16a61bbcba3814280cb01940b3803b00ce026c45a8ce9186e179c29696b9119d026e032816700ce00ec75d8d7880cb059c0b995d300ce068c2fc804d00ca14b404d4065982a0194620409b8bce54543278cf4809b190c4d3861308aa533c1f2861723d219240b6809b305a16dc026804f0a6a5ffc3c587830eee0a948bf9163203e46548cf90ef247a1ec42c9417380ce00ec6bc416780ce00ec0b9816700825e345e4416780ce00ec0b981cb02ce072c1f5431d841630520e5c1e5169233a40e585e50a5a082c36b85f923a635f412bc6e50039090e36b841082e7019c0b94211afce47ac60a416795ee2e94af18b82812f1154428406780ce118cad5816700ce0c7404b416780ce025cbaf809700ce0cdcadc88bb08c65cec11740ed877a3b0204bc0670ee6025a06dc51b182d025e01d849680cf00ec03380ed2b52373c2d2952307be03cc0fc86170b5e03ec30995ab1c32095c20183f9081206940b38525012e595406d84fd0a3e4cac2a4968282cf5ecca2a869c81db019c1808067007603b45b3852d04220f7c2f395e31a1a0014a91861f137622fa076c345000a068c276821101da2d5434e874512361f8c48c91cf000a068c21983df0b5e47ac5b187252bb25a440c4824302cd0d1610880ed165e481434e421184220c0622a94cb0c921e0cb2642af88aa532c1eb91f7002a171c1a2975883c71c940f142118422316458682af000a13b462a8c432866247c43985e50eb23162157c5fb07be306415683011886169462a94330e8a))) (q (ReplayFast.packedGroup 6 0x30d211bc7a316060c04115823d2b52525c0f9803b046e37ec6dc8d1f1abe08146e8423783e610b411b8dd4885b37c46d88387a86646d44424301845600ec11e8c6f16063124180949718d50c06a19892110fe22141c3423d845600ec11e9775102221dc45f83011aee00ec2f1845d085a47a42fb861c88bb549401d88852b821b82216c88524d234f211ed5a90456525c581823d18c90f5e2fd8208846f08ac5818d471b3e08dcb8a4387ab52314a1a9c3af0a250c06ad48301292e372a180cdcf160638640c4845d1b3908f60658e19031231a411e887508ba305c2108c2d18a2311c1d7929a81bb0cecb428b591216037c3e2946101ba5abc372884516810b66ba4829796ee2d642de835284cb54940d14243a4062caa11ed1c50d3a50cc61442379a0e1ac46cf40d78bf225ba062d4bd299a5efc8fb85c702de10d41ef8461018a5cd402180d7057a5924b13823d29ba1ddc3e041b3917a22fc8e291cf0d46193a0cbc42925f9032e115803a80171794065834d0016090c07f40cb81960d34005803b1901032e0e582372d8e032c0cb834d0016019422580ff0bf25d6c30e8189033623243b6887f24d23672065c265032e0d340e5823702de10d40058065089603fc2fc85712c325d6c30e819b117e23248e7887f24d20a5cad981b301950a5e5aa86571d39099614b8197069a002c032844b01fe5d6c0c4876d04c90a5e16c8197869a072c11b816f0016019422583df1d7660b405b8287052e0e1c0cb429782de10d44478291277508de2f28236848717e42794237869a002c07f85f90c3a22fc11b834d0016019422582430602090c14b82d9869a002c03280ff0bf20b621ccc5530c1d0b6630e88bd238a112cbcf94831a190a5e19f834d03960f7c00580ff085a09243118451085a0cfc45e88bf2842183c6124243832e0d34005806501fe090c132c44b0bf25d6c30e819b1192220c67b4243aec2072a0cbc34d001603fc032844b2ed220f4681400b839616bc005403181124eea005c22b0062072c00580c5048647dc0cb8c8112ea0994310852501fa175a132c5e5052d065e0e58243021e08ac018819684870b6411580310396002c2f280c50732090c0d185f907ae35dc132861e87af22fc46491cf10fe597c21e8592877f17ec665439983962c5c63d852d087a49cc16ec5a519090b6611580311c1231f458e820b0bf2205c0d14287af1607c2065cdcb0196369413ac4472ed1032eb8582dd1aee367a018c1cb001600c412180c50196072c8fb85e10731032e68c8cfb08820eaa062c16f086a07dc19f8459050e393a018c1cb001605bc21a81f705b252f48fb85a5018a032c2e6827508c20f7c04e832b00621e2c1eb82a704e6283213ac2d90016072ca5e80cb0b4a05bca4e86170f9600c61ef90b9202a073c1a6809d065659242db83bf03e23dec13a84ab2f96219486390d30fde00c216cc1cb00165b1c16c8ebb0b4a068c24285fd0c3a22f48e495f91b391216230879507be05bc21a81f7067e0e84727976d0cc50b66005824303460b640e596c70bfa38244ba83459aee187c2968b6285b3068c7048d0d2e1605d467b42438b4a072a0d9c3c50689065e65a949d1641036e63985a318c1002e06d800b04563202005c0db183a002c2f282f9069a072c0e7819702c7110421585fd03ea1874a87975b117e204453f82d902c5065e21585fd01b6002c2f281cb0c3a22fc40891cf04061e7c0a78725032e5274682419792562cbc0cb8e271659036e00585e5045606f406d8b07085206cc1218c108367072ca4e8c052fea10f4b058c0281b706f400585e50456072c590949d196a036c11b8877117e5704ada8cd5036619c206dc22b037a179427985f901b506f62f281bc852f17d4bfa40dba9d2331a005c5b3090a17f42f2861d117a47240e5810f0016036c612844f2b4e4d7439e8189052e305c0cd81938b4a068a06dc5fd0c3a22f48e4810f29d2068cafc960b01b5002e2d984850bfa179430e88bf117a072c08783df0c6e1a3c00581a303260cfc5318459284234320c9c5fd0c3a22f48e495f9117e473c681852d09ba47ac21586690155002e34784850c6e16cc2f281cb07be0be42b881b30c4e10b42fe861d117e473c40888bd2392072c0e791eb2ada10acaaa94630cd202ec05c83390326340c67e844f2b4e1f44166935d0e4e038c00541938bfa187445f88bd03ea111cbad954114fe21a40c987f10d851a3e24286370b6617f42f2861d117a472408794e9034657e4a53960b19ed189e30b87cb1a1a33dc85c852d0e1a1b722d9c7ed090b043c24241b38ec206ca245c5fb08860d3a242c22b091612145fe448b8bca122caf1842b085a08ac64189c10a5a188445f8811239e183caaa97250b661e8463d80b90a9a19a439386d30c4e322422487d10dd62154a94448b8456072c24595212a2e204440c85f910ee244c0d188172cbe10ec21e868f0b25122e215822b0bca31f4350848b19111a8611585e510c231ec21e86a129d2068a350c5f90c511a3e1388aa28d1b4d7401182cc8c4756d46bb8c1e8baf1bf49c045b3a3d65f9c5fe4547833624a2205c1e926650f5e20583fd1279072e0e5834d0a3e0c3419387b503960d3428f830d290a0104311837517350c360e5834d0a3e185c2d983d7030a1ed42eb8eab0f963814186838c87af) (q (ReplayFast.packedGroup 6 0x1bec06b8c0918d2109406d85a518c9036e377833b03ea3f5414582fb2965035e06d8c2c814b036c0b380bb0052053419986fb014a1ebc62740a581b6035c01480bb085e0ccc1f286fb08f6100c6348c3b01fe09240528c6281b702ec014842f04e900a605d838f18a2036c01485e508321b8a014c1a900521e8c60440298176136c5ff8029182106a605d83cf1811036e61d80d701b6221c0b340db81760c9c3da9485072e036c2f281a881b702ec19387b5290a0e5c293849101b506a605d94850bfa187c0d4841f128e311a0d4c1a918e50e5e05d84410bfa16bc2f286811aee18ec45f40d78176035c604438f8d8e033c21b820d02ca02742b680ba855f03cc1574373887e0c0a19cc5ff09710c7631c803c85bb17acb9142b98c8a0ae214bc5332aed096e2f48560846f110411b414d885e0532121c5fd06e508d60e7825a8423179401e420982ce34ca101c2c3017506be1a6851e81ff0d3407f4065869a01920d2c1cf072d031e06382348083073c02040e3888a0e3a046c66f0119035e1e7803a817716bc06b8d1701c6035c0d780bb034a17f42f1893506723aec0d282030bfa330448391c52906009459442038bfa178c49a8b3681c7035c05d833907ca10c4a5f81a501c61df466f40e381ae02ec19c8ebb1a3902ee06b81af01765dcc06b81af017617f410485270b6e306a05dc5fd0016305429e842b13fa07d42f1833904862cac479852d02ce187cc0e88bf0da620448e795550406084405d80b902a615349df80e3294e33d2071c2cd09f2038c3ee4243801627f419c810f048633d43e29461065a01840b342438bfa016c29e842b0bc613b4a41863f059a4d740a9815f004655520d7c0d701320ce40d7800b18f23aec64485fb1982241c8e29483004a31da0d7c0d70132002c63c8bfd02c2162416e40d781ae02640d7833904863aec14b40d7813206bc19c824301ae2c8c2f28ebb16ee0b040128b40848706bc06b833901320c743f68242863b06f459142439816545c2fc83f1044633320d7c5b701ae06bc19c8ebb0132002c121851b1d76178cbe987e08487146cbe9896f169506be19c85e301ae026412181af04461f842fd85fd07d506be12180d7035d090e06b85a50016068c2fc8d77117e473c18e951704850c7618e8b0a85b31b9416c40d78b4a035a16cc0fd286d09d61f294be81af0ce406b85e505b209d42188ebb07ca37d4a5f82c11ab109d62f283391d760ce422f833908620f94a5f82751a720b046db412d8dde04b206bc1bd0132002c2db80d708ba1a8c48688a712de17042fc8c0d199a245c459445d9312301a06bcc9f01ae326a210c53514f9102e2fc85fd196d0f5e22795408673002c19c8d7906a316946e5842d0b5e372219cc00b067233b41a885fd0b5e2b6c68b43518132320419cc5a50b5e199c16cc09900160b62180c42d16450b666638c9d085a331214bc3f104150a166478cc102cd08de227844b1a9908166608c48822b530c3728114828302742bd40bf8bfa179c30e883d117a47249ae88bf1022179c21386492fca02fc0a091c903ea113c119868c834b002c6764171875e151a082c22b167d03761058c24813316bc04c81051c965a140b880dd0346032c11584250bf217940f28d5716da36c46e484450c5105c6115803b020a392c06e81a30bf220a404c810501ba079499996850c2a118c115961d034a242c10783370c86396c0b69105228e4064205866b0eee1e0c7c3912321de14848a241058456037404c86170f3603740c98105045637c46ab803b2e9205c4683838719f905c62f281711b91041606e81050456064c102852d07ae00ea102d7490076330448391c528662d5a082c105040a574c6e7420581ba068c2fc822b16e620a401d410581ba002c33681050346546c9c2843b060200ea082c22b0bf2178cba497e9001619b493c40dd8356026604c8237020a0264102822b050a118c06e8d072d0a0f9445640dd846e0264102822b00760a141058b3316222d8c21081f32d0a03745ac42858132392c115803b0832081411b81a30bf20a145998c1f19c2179c149c43f0c510a162fc82852a2e00ec20c8c2f087e0d42142c5e50f1a2d0211ec7c52e7108161028e4b01310816115803b046e06be21681a2813308f414285e70132574c11581af040a17ec24595171a0d081614b8dd4835f0a14115803b08460264ae981f3047a08dc5a08b3316ee2d8c2269269055a081443b884316b20ce422d956281330a1411e8237013208ac01d81af05260b640d184550c2648740c4974908ba33f419d943325b25a2c48c445d8bf6545a16ccdfb1a4617e4a8b42938076108c2f38dd51a8e341ca91844d055a5484149880f06720cec8e28d9f0f5206b422d83d3283d06be115803b050a07cc11e823716822dbc16c8b3281330a142f3823d046e10740d185f9035e02642e982979a4646c46b14099835e00ec142841d03e608f411b8b41116e2ccc93482ad052e21d443481ad08b6547c1e9884d013106be142823d0016117424281af19de0e1cb3d8cfc890b179c69191af087a59ec6de445d847a08dc0058b77169e0e1cb3d8b58850b318c11ec23d04565dcc01d423d847a08ac2f1823708ba574c6158b0d050a316222ec22b00762b84639842d9c2635da11ec22b007608f420c83019c5e11b211ec43f0886) (ReplayFast.packedGroup 6 0x1dbcb488108800703fc0018061013e013400e85b90bf2026c00191f52c16300458c852f192d027e07f800300c20074001809b008232740588bcc813716e402684410bf2000c2f2841f0c522d32030c04101762f32026c00302da013464c801d00822f248fa80ba809b03fc001816d0bca17f400e8b490a5a1fb430f8ce9117a16e48e495f92c1635aa00ec0ff0082000c01d801d009a059c04f80bb0b720b3c590404d8006059c443801d81fe05b4001803b196a000c0b3816d06e1000e020800304560132001c04d0f46026c026816d0006018407b81a30b72007419b852d271103de2fc822480c3018457f4003813601840018aef170214b421f85e52fea49cc2dc8b7e813701840b68bda80c30134030809a81b710f4159406181b6179405d91f5083205b403085b90bf2089407b8b3e81b705b403080bb0b7217948fa84190bf2000c6168293161d026e0b68350809b03fc10a809b000617e4026960b01b608c45be822515e108c62fc841902e22e1431b8af881b70134b0585f90bca026c20c800301b62c840e182258bca08c20e1cc03087a18a206dc04d2c1617e42f2809b0832110431485f9083205c421685af16b101362fc809b0006070c0268b7d15e22e4c29680da809b0894122804c844b2bbc492830715e9070e2fc85e50832000c0e18b21044a08c61ea8e14844b0a4c5ff41c38bf2179420c84410c5210b411281c32b69089600185af1621026e0b6809b01fe16e405d8ba915f61fb45cb409b81fe05b4112960b013504260849250813732d42f28b610a5a026c6ce422582da17941128b60800703fc0208003042b08040d140038bf208c4117800304f2085211ac201046a068a10ac003046208bc10a80410bca2bcc1f997f5075e10fc57c960b15e9000e118822f042a16e402085e50bf2106418e861f119221fc1888bbd110a000c5ea4235885a0e12118c215046202ec020831d1d8e2e6a118c231008208d42d78b9a846b179400281a30bf2085420c84410c5201042d78afe846308040d185f9042a17942168cc5088210641b3421581fe05b410a8497045f02d405d421582da125c2d78214844b32d4b0c8d44843f10b45b1421582da1794100840b042a08041a281a2842b05b41a6892e840300fc00280ba83df02ec5d49517170d05ae10a816b03dd05b6a53816c83cb02ec0058ba515ee1fb45ca416d846a05b20cbc445046105b6bc6816d03ca05b405d819717022e8caf195a915e9065e0b695a901762eb40b6803b0176002c1bb85e50dae1a8c15689070402565c296820b032e170c2fc86e528622e3428c876b1709080657781f328625d9c57c416d8f8a115c11c865f29fe088c05d800b0402087c5d28b95179e05b45e3421f817652ac3728b9b01762eb4212844b0bfa07d422b82ad0dae1a8c4b78907121e2134b8094310fca0c0c074826d0e11080605d8b9317722f045d1816d876e1a8a0b2c30d15ed02d60b6816508ee02d400c855882db1b1c1178403086e083416d846e816b184c0b6816508ee083c05a406f80de07120dcd6e92fe1046608c888d035f05540ad8c52835314e4133413b8bf21874464887f10720b244a08c0481ff04ec3b480bf805215fc020802917e604ec0d48025027603fc0208029021e2e2c05f96eb175906a6020802917e600a402080ff177a084409d81a917160dd41c582c1175906a607f80290082084408789730dde531c16096b11232066434483d6827701040148bdb0052072c0208bcd005201040d480ff027617f420c857f02e2582c5ea41a98052010407f8887177904ee014804117e600a402081b881ff00a40208b9b2b5200a40208b9b045601040148bdb0052010404f857f0052010410884190bf22ef407bc43f24f1027e0d7803b172900a604e806101760ccc21780f70052027c29283e508f610ec124813c81ef027404f85fd0052179c03080bb0666187c45f8811085e0f9423d843b01a2037c1438201026d027e03080bb066616dc21786fb04ea486c01485af071e02ec0308333085e1bec13a921b0b5e25540148ccb017610bc1f2847b0876486c2f38619117a22fc8e291cf0f561bbc14240618176018419380ff01ee00a42f3948501fa06a404f8531027602dc21595550c7e373a0d4c0bb00c20c9ca4282b701fe03dc2fe80290bce1cac30f8dcf117e1c740d4417d8d9e05f2030c10f005203dc07f8d45151201820b1c44f23924714075821f298623ec11240ff81ee058c2db80bb290a0be42fe80290bce073c08780ff0c3e12444934163805203dc101810f02c616dc49185fd0a4e2a940ac41639d9200a207fc4410bce0acc0b140f781760cc407b80bb01ea32d207bc5b7017603fca4280f5077e02ec07f80f512aa16bc01480fd290a179c30f88bf05f603dc22187d70dca1c742b340ff817603d465a80bb01ea00a42d783970bf203fc662977319390e5e646981b24d10e3e2fc85fb07e203fcbb98ca285f7232443f802901760f3cbb9888501de32aa06dc43f0bce0acc30f40218042036a124c0df04910ace21188bf22e62322124c5fd0bce087c068881d0a4a2044b31813e835317ec2f3893681ef4f5c65140db87b60acc4a940a58b5e12a2014c029017610bc19980a5013a033c106889701af04dc0b280c7818e03da052c0bb0052053462380bb0052029421783332436))))) (q (q (q (ReplayFast.packedGroup 6 0x1a401f80032866193ca908af8809b17ec2f3861d117e204437a88c910fe22f48e28005000603c4b45865903de14fc2dc4031807e0184003801f0bca17ec30e88bd238a16bc0029433170a0b240268c02803f01842d7801f010a16bc002800300822e4200fc061000e16bc00f8489000620e4ada8bd901b62f8a00fc005084a000c62c85e50131001e003801f0062179c04b85fb0c3a22fc40886f500d2027ca8b8bac813f473c40886f50d462bca04bc007003e00c4042c069017e1222034c01d016216e2018c007003e00c403485e50bf6187445f91cf010a0104002851b16fd021600285da80d30f34042801c806300140018b15006216e428d8c2480630f340028003162a00742fc808501b9007e018800780d217ec08680070bce187400f85e70bf6187445f88110dea473c0028425003a2bec0f7841123d616e439680ab0456039a003c069000e179404f400780d2043407080050bf61094030854b0bca2e1c208861d117e473c3cf872d0e5203ac0d180072a4a3012034c06100d20434068813b0b72068c04b95250c6e03da09dc0030bf220e41128be281a3000c5828b6701a220e4132410d8b5e0182034c00500062c5462c85af00d22e42078cafb110a2be2075c005003a08ac09d40e1800a179404f8b0c81a3000c58284f7164d02fe00185f910722c14a8b8bb481630c9421783472b69027e22184190bf649e204cc005003a08ac00186e31821025e002800318b22d9c6869517003a000c115917c80c3001400e82012f46068c2fc861d117a22fc8e291cf00c250cc11a80bb012e110c3e886e52a6a0acc1024097803a0014bd18201034617e430e88bf00c208d405d88bd238a50cc8e78097006210bc19292210409025e10081a3085a3722030c42d02cd00fe01d857e806300742b780ba800b000c0d28004800f17ec30e88bd238a47240fa844f059a4d74a61959b046603840c586930d8203c2002c03f021e007404b8061012e001c01885fb000a00fc08780030a5a1794105861f117e06cc8e781a3198216645d74097800e00fc08785b90062001429685fb0422187c45e91c528662f52003c031000a072c01f810f04220c7404b80071799025e0028211006217ec01f810f063a187c45f91cf012e0d6c1e68099000a00c401f801d013e08ac5cd409f842217ec087831d0c3e22f48e28201003a185c22780d1298603ac06f86e504f609f42d68420812f007415b8005042200c42fd803f021e0c7430f88bd08b2125c19283cd2ef6025c5cd4099800a00fc08781cb046a2f32030c22b03c90136115801c8063000c5f98005807e0014018804d003a02ec058803b00c21794221852d2b4a1d1465440618132007405d80b1056e10dc64e81f700c1026602684430076179404c406182de0f149dd808902f1013600e80bb0162013465a4031800a007405d80b1013d001601f85e50062124401d80312e1602ec00e80050a5a56b46ce4005806200ec22785f9003a02ec15b810f000a185c22c852d0c3e03443eb88bd01be1b94b65827b04fa16dc2104031807600c41e580031b6d00c6030801d017610dc0fb8003017e36440b78889078a00c205fc441007602662fc8a0080c300740018dcf009b125405d403f81fe0134030803f16dd0186026801d0132013403081bd15e50186026801d00c202661158af080c30134030801d064a114c0018b052e1620ac1388af880c3000c0268b0515f6110c2f280610b720262030c04d0bca000c5828afb0886018404cd7f515e501860268afb00c22c040018b0502ca0e1c57c8099081e2bc204cc003160a05941c38af92eca0072030c003160a059422184190bf6178c93c404d8076013400e81f7017602c424a806109222d2458e81852e162d52030c01d017602c4030804d0b5e00ec180803b070e02ec00e842d2eca2d62030c03b0b5e087a01dc0bb005216e200ec003034a00742948061035a56a400e80bf0bf604340b680990b7216bc01d409981322e8ca8b8b808077043400e8173017e06b40b685fb00c200ec296861f117a4714a1981a92e9234ecbb98c2883530074030803b170206a45df416d80c256a400e816d15e906b605f810d035a007446985fb003a018401d8d45088628020d6c0bf003a03fc2488b3c821b0074030822f177902fe0018d5d003b000c0d2810d017e0184ad4801d0176018435980bf821a02fa084c1ad271d02fe0848003017e2bfa084c0610076109408480290bf61ab45b0410d84d6042600181a5021101a61da80688213018401d84250bca000c05f82010212068c2fc8203021a10fc3148003017e0132101c06102db1acc05d4167800637c2086c0031b9d04260018bf280c303fc03040f7800606945d040e7972e20e464c405b8b7217e45838b231aee10b402d88bf163250cc219860f163501968e78811085655548f5956d14fe02e4334885480c3000c0328061199609ac646409f8006332a032cb2100c3018403288f300ca1ebc026409b83fa0432030c5fd04020184479816709b2179421281a30c3e22fc8e7879f0f421cb405580031ab9018659f85fd009a17941008b6f000600741018061169a11cc49c842d29065ac45b6891907ae0664aea80e70c7a2c3a030c5fd16c2107c356804d80062dca00ec04115fd000e00181cb003a1e5400584612d2a48fc9b186fd07be) (q (ReplayFast.packedGroup 6 0xcb1d96f701b6303c6198c230dae02ec156847506264a1a06dc0032c7617b4bfa8c871a4a339450b80be81a31e8c065c0030b6a107c06580d11b3630fc6cb8ca10bfe04e406186ad19e603bc10440d1800616d4065885b083e00cc07080d10bda4774bb997f501ce03f4075824301b6530c3d486e501da159c1fc82f3075e16bc6dd40ed800634043a28d2481d7000c6698cd7070e32ba073c00310b6037412180db0d5a1ea46b287451a7d0386001885b083e0f4c0708c7118ea303c2ff86ad186603f4a078875106a597c61140e18006216c20f85ed23ba5dccbfa80e101fa1164073811501de34a2073c00319a6335c64385ff0f561b942b340e18006216c2f697f5021e037412180e115ce05646b440e18006107c356911081bb000c6698cd703b6324a06dc0031bfe06fc6e140d1800631c463a8c0f0a163132065c003083e48ec6f98df71b1e0d4c6da40c58006317cbb98de48187000c6cb8ca12e1635ca05fc60102b102ee0fa828e816b001c2cf81a28163000c2e240af8006366c6608dfc813f1b5c63d4057800e064a00ac0030b8a01a2003c007002a015c21a922880af001c115800300ae0054a6d809f000e07dc06285c480af000c00a83df000e536c0b781f72d6e027ca5e91f72dde171c2e585cd0b8a0adc23086f92d2a233402b82e702f9027e001801529b62dc204cc5e92fe9016e397809e802b16d4001805b000e08ac00a8d73015e35fcaea84951d7636546798d9b0bd20264a194015800e231c00a40af800610f41d58ca0802b000c02d801516a1016e00388c700b502ae001814880b7016c01880070456000c6648003084a18040b88db480b7000c00380692c16171200ac5c52c16001e2da8003000e00541048b43003f000c06140158006001c00f80152baa3aec02d82af1ae636546cd80b50bd250cc6798099923210a436b936480b7000c75d805b0186000c5928b5b2e162dea02dc00316a235cc6508d9b01ca1bbca594015803e016c04c83df23ee178400a803103c6107c04b8061013f58a43cf401587be005448584632c2a0c8439b80ec8133001c042c0031b1d016e001800700b6030c034401f800e0f4c00f84311d76511c228888f2e9202140b7833f27761de41408262810b000c5a8965b1941007eba48003000e016ca96843502de393c39280850b8a000c5928b6516f62dd4300841f003d021621a816f07a60cfc9dd81f7275a02bca5e405b80062d446508d7f12865a3a014c6d71a2d001e2da80031ab6000c003802908ca02142e2805b16f5021621f96852666242c0c480df00c25bc44428875109a2164440873d2c261b9498180031bde493c68d406980062dc2014c003000e01a404285c52baa5d240148097286624648e78cc10075025e0018df68053000c6e180291b7502160018b6516f6076caea89191c1e2dd2034c0031d763732030c0031b69016e00183872e922d6a003c0070b6a01360018cc8800f16bc212800700820074220846d10ee473c6608d568083000c2da8b70807f1b5c68240078b6a000c0038cb91926575475d8ccf19ae00a6ba28cc0800f000c6ad800303ea00a4072844b000e57542e2924f1a160ab436b8261103a213c30888490081001e001844b0052039430081f5084a00fc0268ebb07ca001c660890723924714424805b2906370a02dc45100b5001e00180071bf9016e001844b03ea241c48991c9238a2134110818907de21c415694831a51013600184250b8a374c6858cc1055a1b5c130824080830a6c6d1403f800600a407280310076330448391c9109220bc6da403b800637ba018c0031b9900a6001842516ca2d0c59295d50c023aec5ba8b7b0e5e007e2f4943f290500763008e4680170f4c0d8827729f1001e001839d1a41001612a8003803a08ac01880070016072c0028029007e010400185af0916016a001c03f000e002c0e5801d0ea600a400185e5006200ec58e801f1949010601f80070016072c00e8753000a00a400185e5007617e46028b07083e070a01fc0070016072c00e8753000a000c2f28031007617e4b858809239e1244621842b2ada1b540554003803a001c00582b703961d4c21980030c2e1f2c7558ead02f100c601880070016072c00e87530c2e00a401d85f900061f2c7558ead111200fc5938cbb0bea0d3a01fc0070016072c00e87530c2e00a400187cb1d563ab444480310bca00ec01f85f50c6e0eac5ae403f800e072c01d8029001600743a9800316ce0f2c6d240318bca001c0e5803b0bf200a400e800b0ea600140018b1518221edc62c400781fe00c401f8085000e578c6764031807e01a4018403f8082001c0028003007d01060188007003a02ec21783250082486c02696eb193901360038031017610bc00e83250082486c2f2800516161d8c6004041807617e4018801d01760c9421785e5000e00140018b5311aa3102018c0070062025c03080410099025e0028003000e00745a98c411b0218dc1158ca2806300c40308085000e122c6bc4085800e2d32030c007000a2c2c1f68c36806300ec2fc8007000a00740018b5300623102020c04109162f22026c00702ca2d2427b80cb163100fe0d28b828063360431b834f194610f4b3d8d74803f11243a2852d2b49001e07f8061000e16bc00f85fb0062179c30e88bd117e471440886f5009a) (ReplayFast.packedGroup 6 0x5b60b682352e1606120b6d4db007a0ecc67d40ed883e180c356844310ea47248e2821d2926062439e8cdf072a03b4a6d8d190cfa00f207cc41f088603e40b68c81041b11b41e3833f10ea0e6443b416d841a346207cc16d01f2068c106d4d70e8a33ea0f2c30f19b503e62f6844301f207940f8c8a315c9079620f85ff0d5a337a07cc41f285a03e411a818528662464490881110fe555493d80b706ba09f20b6cb0302da068c0ed85ff29261cf4405416d883e110c8db41658bfe230ca49414d8f921fd2093c603089e47cc10e411788521e8490185e902c903d619480e101df0ca419787c901de5de204dc1f9013503be36b8cde81d30b547ab81d71ffd035e36b8d1c819b1b5c60e40c78dae3202022ce3f1c0e074472a40438f8a001200bc4552b560e2400b8068805b09ac3fb8208802f153c00b84551a6e19fc0168045008660b2016c0170712574c01e829f0c8616847ba808701d5005ead481a3000e00b4b52951d0a9e031c21886130b1e005c10640c7805a56a40d1800708aa10c40e4939911424872016c455278e56a40d18007036a06ec48295a90346001c0da81bb007a0e24016982d0ab24c641e6829f0c8601668588f7503ae403a016c82f005a1004ad481b50712190c14f8fcb21ae01a408b8f75008a083a016c1bb2b5206d41c4882f053e190c29a8101041e143426082fd005a01140288005079a1afc152839f0f0643bc87690eb20ee4384858869300b1005e22a9759002e487205fc1f1003e5dcc10140a584a61992010c0e90b4a0cc406b80a90662035c07a809d0b4a03a41f382c3086616dc2a8824b2bbe559c13788fb017e20dc0528369019a1b640108127048e18443e590d31ef6131c8634021827a0d6401080c6817f043c0b6821101de08c40f280bf01cd03a62d295a9009a05340308333085e0f9c23d8457012e5c2c11040d78d8e0274067843701ae0832062c0c501d10b3e0b6821108fa03c2166c5af04890b2610f95f904c500061bf8711150a1d3c000934080cb019444d4003800658ea15fc0032d3d00ce0018032807b000c01e42b3800613a20f0c00303c10abe001885a8547000cb7b429f8006594a14dc0032dc90a5600196368527000cb16428f800636fa143c003173d0a160018a1684fb000c5d9427b80062d6a13cc003168509de0018ce484eb000c649426d80062f0a135c0031a7d099e0018c4c84cb000c6b942638006368a12ac0031b85093e0018cce849b000c5fa4249800636ea122c0031ba509060018d608473000c6fe423580063492118c0031bd108be0018cd2844b000c6384221800637ca10fc0031bad08560018dfe8423000c661420b8006303a102c003195d080e0018ca08403000c65c41f180062c920f7c00317c107960018dc683c7000c52e41cb800633ca0e1c00317a106f60018d948367000c6cb41b1800635fa0d6c0031b3506a60018bf6834f000c5eb41a580062fea0c9c003171d062e0018b34830b000c680417d8006321a0bcc0031a3505ce0018d0a82e3000c62b416f800631d20b6c00318bd059e0018c3e82cb000c636414980062c4a09dc0031865048e0018d64822b000c6a541118006376a086c00319ad03fe0018b7a81fb000c6b440f7800634a2078c0031bd503be0018ab081d7000c6f040e980063622073c0031aa5036e0018d1481a3003c00d82f708e102b662d8de31b8a2abc6c1402b815a54d419180d10d3e1f3c9db802a81a302b4a9a832301a2036c175824f07f609c407383d1054d039e1388459052a0e8c353802b857e00aa06dc3231cb902b60568459086e0adc0fb8797064654d413883d105be09a2056c27101b60ba41918493015a0f4414f40ad815a048cbb740db864654d42498271056e03f40568e572efe4b3cbb78383049a237c33982a281a30adc7bf9212816716d405940a380e612fa038c32f07c2490cbfb945d092a1014051824b2f8646e43c080708147000c921843b092a115cbfb83e10d660cbc06580d10102028c06d80e1212a42843778cd718ea366c6f580e52d1656fa070c0031ab5036e00186e523fa356c00190952102036c66b8c751b86366c072968b06fa5aa206dc0032e0e303c6578ca106fe5a2cb7f40d181965fdca2e924308ae12541f0832f01b6034433040db8006356c00190a10dde16bc27440d187c21aac92a807b03e216bc9d840cb821e015a02ac0031ed642bc73f8e8109aa38dc26990ad2152015406588fb27ee3f8c27f85853062157c4589573280e5eb4431906d216a3f14019900505aa07c41af811115ed01567b590af09a642a426a90ad054a1a1402a84a681973dac85784d51c6e142485640c18be25782054c0031b9a002e00185b51b1e000c00585b501a25bdc065810f0152036ca4280c081b7000c20f8c71181e313430081708183000cb1b80c1075e32bc09c8d008183000c4168067190d02a606885b50016043c06d808b00060b0cb1b96f7021e03840338df92d161a42033c5ed083e4a5cbed89310d0621d443b87290e5a1b4c426823310225c940a8815d06ae21a405480c10fe61f3441f883b01d21bb403340e180065dcc2d78cce8017000c06880cb0b6a043c0058a5d187e365c65086010272056467994850411002e06581a701a216d4087861129fe582c1c6800b01b5022e0018c66801752a4005808a81b7))) (q (ReplayFast.packedGroup 6 0x18bc16542ef888602840c480eb067202b44cf8d0f2e16160c0d1859705dd0ce60c48b68815b17b44cf80ac83130ce419e801d067a0ce420e83451b4e26640c4803c868b1a5419c841d067a180c3568d4e867b079465e433981d616d401e8339039e03ac0f2859d0f1e0c1c0e78da7038e329c75b433981d6517c62d43258766110c20f8aab06490cce2cb81a2815b043c0ff97b7197a0654087949510ee21fc199892101590cce07585ff0346165c2d28ddd2b9a00f2056c0eb292602b46ee95cd062316d401e40ad81d61e940ff8465239e165c8f581a30e4a1d146d3944d06ca02b401e42ef9b065dd46ee42d5829e50d420942cb8056353a15fc1910766609a0dec2cb0662343a0ccc2d50cb603a20b0c1990326070c0b0824c83330afc0de8166832b0bbc68740a78b3a068c35d8da707661f0c1fb841f0b9e32f201bcc5b1b4e0ecc53d8ddc803b04e4687400d8bda180422081f5083e5b54236826f15ca593c43a88770da647241198811043a55540cc8195014e00dc006863d0fb21f4c00e82b510d6210c437871906ae0cf2183ccbd083e11041838311066611b443a91c92fa2377a199c441171251c45d597f50bd216a45f3431183460cb401e4307860e068c01e97d1239221d42be430788820284087831112e22fa45d58601060e2eec35d976517d50c4622080a115560c4440e88772fa25e3c6898d87075a1aba188c41f0622173c6ef431188822aac05083ad065a344c1888d86865b107c22096792fa10c9e0ff84132e4901c6010807100d1081e20e96e72ada1c943688e1f2b9e053c1038944864b24c453d8723039a1a0c38886c10e8622720b8c171036210740b341718832108c0b840bd821e02f2191c06323c606ba190c0d91f8602f605e8178863b080c00b81668627005c02643118662227a187c43503ee0cfc9d6876b0eca4c9435586cd034202941b740f3803e03ca172c2e50cfa36ca186c3c908a60cb423d83fd07810c0e89e8703227d02f603480bd01150bbe5b480bd18b506be34b936c823304640d78c3685573edc3808fb8852717bc97540018d360002147c3b3076a099213dc1b1048a1fdc13141b98372005c0c580ff0b4a02c401894e90b3200f41368279887e0382136c08504cf0ed471a803a84af190c14f909e8373549404585a5007a09e403083b106765574212825703e605543fe81b9101e08fc1118097089221a415588c5053e1b44217832f05dd0906bb981930fee099a016c26d005a090213cc0ff0109095e07f80850b4a00f4a92822b011600c41498aaa837b055c0de418b81a601a207fc0ff0293007c03440ff8f46034c00f80150456549413c827b002e052407f8455085617b48de832f0316076636b81d90f41045e104813b2eea0902079c1b102e25dcc12240d3ab5200c412b843f01e60284069830d06061e8c07680f681e70c0c12b8b0302f21b5c069841f01e6089413387a302de144c4ac83b3120e064c2d7811681e70c34a2080f30bd200ea079c30d01e600f41818257160605e436b80d3083e1e840b68907051e47140ed87a304a9095e11580e081a70c3411580d3061e095c09d80a10b1a0a4a12bc257061e0c34069843f01425494133955d02d9095e18786d7061a1694069841f0456064c13681f30bda480c21f82ad28f2241c434884d2a4a069c4ac837b034a095c1b9430f861a0c0c0698c1d0bda08ac13b843f053e2b9202fc43f055a017c2e8430d86060a7c3218033213d0c0ead487a30f960cc485343018dde531cb5894450d16246217ed16505fa45bc383916a85fb459417e870522d10bf6381916485f738143e542f7a15a42bc26790a885e715942ec41eb83d624ec3d8869885d740d41758f74808b523c02242eb83a2403a174d03303a24032172c67d031a331a0bfcdc91b3a373c0bf8dca85bf110413742db832607bc137c41f2d79083e300830683e33dcc86a84d1217d07ae49d81eb09a2130c7d241eb9f36132c8bb41cd888607320f4c43109c1079e172973f004d06ae0f285b52b5256ac3d180211c3206aca4b840307f21f2c14f86430152079c0f581e906da3edc458918709a6131c8d284e5232507963d18189007a07c40f28de301d60594377843f083e083c2348875238a1eac2dd9479048f1b5c687420f83e207940758165160610fc1d98cf90b5202646d441f183ca2c0c0758165087e51c40f883ad07660ed46228d6d083a0cc4236889f10ed07c6075947118b607940758165087e29ec07585a91bb90796ad48dc4831316d4075416d8dae10a421e83b328f10596ad480f98b6a50b407c81650f4616a46b18bbf1a8e357c0b68b031a7505b622183b32866248443f857908ea30bca388ce082cb03e4a1685971aad03e607c859d285a356207cc7a30b6a00f407c95ab07f250b458197e90ae238642da81c90a96186c0b28d411a6a0ecc53d8c350be2517c23782130b621e2c3c784a52b1201f471c8d5482cb2c0c29c942d067234e207cd42d1a8903b63d2846501f2307421a80ed02da03cca20803d02ea0624a16804b02c9062632187cb053e43c20b2ccdb19c606440b24175883e110c35685bb0bfe07c20b2ccdb19c633843a2816482db10d420f87a508ca068c2ff86ad02da17c402581e52c66390a0b6c0b1031503b664080f9183a107c30186ad01da5e3c0b6817519bd) (q (ReplayFast.packedGroup 6 0x98418d88b910861e7401cc5e900721c4c046421d8dde150a04ad03f20960bfc7ed405f8dae110c156805f0b7e025448c85c3290500ce01980d3009900ce0198335043a088c114803084631aa4be5422988960262111c32b01c1087619881788067034c19a832b00660cc414f803b288208740b980032aba2b9210ec0d32aba00c400197f4834b085408680fd07220692092c45b0cba084c2e3921d23aa06d409284bc842315140ac41f1800202c200ec4d3003907ae295801c83cf134400e41e5899e00720dec4cd003906be265801c8343132400e4187898e00720bbc4c5003905c6261801c82d7135400e416588b6079a068c43701a105862f9816a80c7018c0d740f981f2034a095c00f091904a62c8852281ff059406940bf889a0bb204ac429012902962f681868137026c1144023948a008cb9b406782f61b7a000c59d0b3206e40004057841602fc1274001814a019c0348001044653a4001805702e211b443b8811022e16940b8846d10f61ffc0b082db010e03943c485a10039021e07f820280af0004033806900ae02942d0801d0a6a0214295909b007a021c1da8f71053242b207fc2871556082a06dc28f01b5019ea7480670042034c0528003000200f42cc826c814b088c01840678b4a019c11180d3040204540b98001036202ec0f780a50b3209ea052c0010066443a033c0010b4a02940e5827d076a019a052c0d30006000420f80e100ce11b443b89830109019e0708001010a119c0bc400187ba1d6c03387b90c1a1f041fc8001080624f2033c4b100031684a74800080ab4fd40624001837a1e2c02a85990002167407f85a5037a00740a782230a6a218c05281290c860a7c895913d09a63e1c098812b00cd04a6111859d029e03fc0528435000214d402a80cf0f760bc2052c04d00621104137808a80ab1664000859d003a218c29a83310c6a04d414f805480cf1d6c2cc875502d205dc46885cb0f06019c37b86f1077a029434340678c1a1f04a77840511b101568608f7509a64382000c5a5037a1d543ad81e50b3201543d986f70de20ef40d080670252218c129801d0ae207ac01782f703e20844267908b20ea00048724211a0e6436c000908883e341bc8428001218507ae144923d018904a63ad8e0527d20c3c144858b05e60312033c75b03ca015437b86f103421d541de81bd0b321694052806710c61a1a033c7b3068257dc9f4830f04a249f202ac75b03ca16640de87550c1a088c3e084030f065f0c9fa801d0ae2094cae7823b00ce0cdc094828103e200bc02a81eb2f72436a0f5c4d5099e1c147cf41e5837a18343ad878103ca1f0420184052f86573c35c966d014907963aa86bd077906f63aa875b05c20c7c20183f9077a5eacb2241b7815601a20d3c5a90c5618949fc4195856e10bc22984148313021c00e4159a26a0c0c89a87050e0e450a033c0672139046e84e87072135046600780130f0a0712078c01f00d20f1c3e5876d0ae2034c17d807b25f203c4801909503ae3da4141979c81e30a04bce4035803a00d486340ef804201a2075c01f0109039e0e7811881b7069c1d781c2818b13d40f5801c814f05f4010814880cf426c38290a0803b019c07580db018a029c00e8c5b029a16a419340db82b203ac3e48e4d01ce036c062801d18b60f6407780f12b9a2dacafa8d1112965c1c6a840f187b2007462d80c5014e2f9c57e95c71756252cb838bba81df029c01e80e701d61f2400e8c5b018a57346f38b6b08ae57d4240832f1a21039e2d480ea81b7031407580a7003a316c5cc95cd01e1031606280eb0f92029c00e811b01d6203c8e480db01de204c453814d01ce0f643e4818918fe0cbc125980083130074b008c5a81cf007462d87250e72039a0acc0eb0f92029c00e811b8b520b5408d40db81b603ac3e4865081df57e42d380ee8237060480a40f18b5232fa077cda70d76378a073c2dd197d036e2ce80ea818b00f4053c0a728c20cd4197801d032a036432182471f95029e06d87c9003a316cae980a71b4e03141189203120e4714a1987c501e1036e3e287c9003a316c0629203120e1b5c10885ed014e369c16780f107ca1bbc42380f52129031603880da814f1f240538451003a558c2cd833f0189029e3e4807101b6007462d82310f8a03c49018907238a076c073830d006f578c034401d81d600743e48066803b00746e285f128be00dc00b90a701de378c37790f5261614347f98b6901ca32f2033c01d1b89012e1398026806f17c40fb801d0f2a0354303959916be18cc3df87bd00ae1bf428685010e7a00f46a1890b0bbe32cc29b858101ca236c0d1401d814e316c2f681890096079408781b701d6353c4758aa5197a49a429997f515ca593c0ac801d10ee1b4439286010662204403382bb1bbe0c24aaa8d830b2e0ae405b8259058e06f401b40a78312012c07594710c86343c36b811a8097012c6f180eb0b6a03ac10e843f014e1aec2d48037806e00f2053c0eb0b6a029c01e421d9a9e06de0c4867b01d506260258de280cf07ccb45806682eb0f0c35740ad8d920cca025c18901d602b462d833900ae00f420f804b1b4e0ac40db404ba92a21d48e480eb0312015c221804b197a0c1c301862f043a1d841cd8d4e809703ac025822b2a4a10dc0ba8d4e815b06241778da716d2110c05080ad1a1e) (ReplayFast.packedGroup 6 0x1aec0dd81c70302039c7ff40c5835600e41968635007e06ec01981ab00720cc40c78571039e16c40a7853328be1e3c3c5881f00b2031437f88fb097e0a9432086b4829f00cc03a812f026a0a748d693c520be41940f2886320ad048643a9770817f0cd40d580e7031e180401997fb2e4a113c2238813017e229c12d8dd50d76367a05fc1ab066a0cc40198c3719d2360421386bb037635ac6bd927526765c9a01cc03903be06ac03a8331006602fc60e8c010dae4aa409040bf807201d4198814f018e070c3d280be838700e40a781ab00ea0cc40e18c790c3606ec66241c3835601d401981bb198a17a430d816d19461aec64b414f806601d40e181218b52331201cc075066a32d41a681df00ea0cc401983dd03ea0cfc35d841f029e307460886d7088617fc1958bff055a520c1698919246a473c090831b0f4200e494a414f80ea0cc40199441018210d48f680c7198a053c05b85390bd25a8c486890f114e212c2aa872506de08fc1688c8083eb01d40d583dd066200cc0fa85f1288247b40638cc5026617a424f85f515c907d620f8571039e071c60183b303220ac482887c31821077e0ef81ab066210ac03a80330b5233140ab9727057e204443b832b292a231404f86bb2fc5077e03a83351969070e0d58075066a0cc463e8ef5193106ee2d48032811b1b5c04641b5836a05c40d78fa0836b3ea40f3917a83570c4401940938126458a0c3cf752182061c86641199ef6431c0c390d281ff3edc8c98187230d03ee36b8cfa81273e4c0f3915680eb1e8c01985b1066200ccad581b50c8606ac01e83f908062c0c07d8e19012618242ce80750c661e2c3c780ff0a3a0bf403e83b3076a4ae449e8d6e81ff00cc0da86090b3a01d4319878b2b5610242d48e1903560464252822b03f24cac95b85df0a1e03c2049c7a301fe00fc04941b58a6600ca01fc335066200fa0d4c1f51ee1067e8c597eb20bd05de3e4854082df431c86f817121a5045e87481e521bd0426a0383bb027d03c60bb80f1217e05c486540f183ca068485d4057853e190c8a340038062000c034808b0002068c0a4960b0eba03c41bc95e3001a015c48596130212037c372825f04f2022c20e846d10ea21dc4268811060a16bc08b40578b5e015a001d60b01e200041e9837901a6000c05480330116059c05080a682cf1074bb8813910ee003444f823481e3582c07840f38ffa06ca078c167007a022c1d6800101e6052401980d302de000c0508175046a03c4853416f822a080410f844b2b6220748e7889f240605ca079c167007a022c0b780d300d2242c07580df076a03ccb4587fb0b5a06240f5811e82df059c01e8001011605bc0458003076a021c0f180eb0412083c0d9416f8bda0804000816e82cf022c0b3803101a601a41f4887710225c9401e815582aa03aa0b3c167011600040cf82010006021a0cfc5ed06f205bc509800d05be06a40aa81b282df07bc08a81b11cc6087a0b3c08b02920004069816703de045410f8201072220748e792030c8e05ca0b3c42b0006284c23588770c8e05f413e85cf046904ee0c481de826f02745bc81370a4a02dc27d4121a39e492442141138e361e4a085c7c5036d010e02e804302760c3403480ab0f8a088a021c05d0416010c05597070f8a05ba021c0690066042c0898c1d00ba010a089c42f00d200cca5d4043855a1b5c105844b05460d341308919298e010c0b7410ba376059a02ed5a900d20f24089813b01ea042cae18271238250740dd81b5057a009c055877500b9044ebb3816f037208942ff9483123248d437795a900d2067c60e82ad02421b5c45c81131229064e1098193049a5dcc0e14213807608dc132816701d65734034880f01a6472410182132dba06cc00082b2846f090401d4177a19242f40bb90d484533ebc0c3918e830760b423f818281b7036c13183b10361088e105920102dd084e10195f904c9001e00381a283830f840e087da83eb435400e90bc82ff0a9c15488fb27ea04b6096817e83b30a9c0e0c2a900ab23ec02a417f9eda3dcc0bb8f6e824b0ea4092412d825a42fc0c390ca825b06f400e90ba824b23ec1d340f98b4a177205fc093066202fc1958cde817f0cd407c81c1065602fc69794410132355a05fc33501f207041958033017e38d42d48d56817f0ed41884093866a04b40498dcf087e02fc0fa8c68817f0cd46e783311a3a00cc2d4859d0b6a37c46fa803d0bd2186c0b68d91024a36da049c44d0dde02fc0bf80330662107c32184390e121c2c2d4859d0b62207c0f281a102d646147ce917901264c6a0bfc0330dde04b419a81ab0b52167401e8b0302fd02fe09683350662084c6828c51084e07cc15686ef0bda480c0ec89071b3a0f4422d80be84271134019812d066212642d481f5183a318c2f48b0303b2311a0fac5ed15c906ae2db81aa825b0cd4198812d03ea084c65a8c81181211340504213866a0cc4109808d1a09084e30184990d5907d619a83311a3a332c63481391b9d04b619a82f9025a332c11b83351b9e00cc2d484d71be104b601985f1066a0cc40fa8cb5190204b42ff859d198d04b620d86ef089a1eac0968921013a024c43f803d042617441da8c9c83eb1bbc01983350662530c48f8823011a34142ce8d192fa20c42046c2ad0dde530c48c91cf246a07d422684290582)))) (q (q (ReplayFast.packedGroup 6 0x11e40db405f821e017c05a803c80bf16c40c4405d809a025cb8380e08097012c1a4826880971c7c025405b81ea0394026400d80d2007c00081a300b6022c0188085001a013202dc069019600f400081a300620cb4026400d837e578c0064059805201a400f80f50626039422582f91fb20864bc280111042060c3ff80b70136047403b807903d6409c99a902e808306d402c402380822d340118b6100b61dcc5b9405b80ba2d5c034805b16425c2c048405d80822d34011808d16c1008e02d8b2100be180c02e8b0f083a110449c80690bda02645ab970b16de165c5b680a5159a5f6c494815f02a6008a052c041169a016c590805f0c060174587893901322d5c192803d07be0294598841d274617b4423880f040d026602f805d161e107402d8b21088201041068b4c80bf01a45b986bb16e602cc5ab405d80b62c84034805d16e61aec0628b5680bb01045a6841f00d2536c01e805b164226645ab833f078e01748e294212986116417a405d80b62c8420f81208083010402d8b2100d2017c5b986bb00022d5c5b786010c162c3c02e80d516c1017e02d8b2100d2017c5b08363015a2db202fc06900be02462ce8b6e80bf016c5908603089e01a40c787ad095e2d5c0f48b0e80b701a402d803d00be2d340488b572a4a2dbc2d4861b16d9024602f8b4d00b600f403485a90fee2db202fc06900be05345b0405b80d2017c5b0805b029a2d3202dc069289a2d5c02f8b6101322dccae98b6f002e2c3c2f6842b0b52016c5b6405f81ce2d340488b7300d203ec01e80d3155e2d5c58787df1662017c08240fb81222dcc07d81a301ce2d34034944d070e2d5a07dc0e7169a54945ab80d301d9039e03480e7007a536c58785ed01222dcca268b5707be03ec0d19433123220448e7956d040e396a07dc0e701db169401e40e781222dcc03480e7161e2014a208b5716da17a44298b6f02da1fa459840e781222dcc22180e707662d5c0ba80a11661024603480b30121039e5578443083a24e4034868314f624c43348b6d0b2e068c2ff8487039a1b04349873081a702cc5b980690fee1eb45b6859716dd02ce0598041808200f2059c069087a01741d98a7b16da165c05981a280bb01a458780d316424ccc48585d500ba2cc2069cb0f018b107c00081a3000e1804116803c816710ac03480b316ae0afc2d48b6c81671aec03440998132050c598409980d2118ca8d8007161e07cc215944d16ae47bc06f809916c23fbca6a86e5169a0cec11e8845167d026603484632a36001c58785ed289a0b5c5ab405d813201740508b0e813301a421e80918d762d5a02ec0b300d1013e027813e808756449a94037809a0054030402b831e049a00ac0152ece017400a8003012218540db802b020e040424e875d071a0f4418c88ab02ca143428b84a10b5a03c2015c90b002b005401b805d0b32034c0d18069002e010c038803d01d61ff440791c5005603840ed8096806f08ac00a8017008602640698036813309dc07b805d0b3208d42ff8015002e010c2f680d32906052448c81cb1022489c04c401581a6005202ec0d302920214069974900ba00f400081a30c3600ea05fc2450c3606c202ec0d300ba005204cd7490079017601d801701a60174034977301d502360bb806880eb0554045405984524602019c63101e100a601985a90052023419a80591ba202640d5803300ea376406286bb1afa1fdc6d040758052023419a80591ba217a41988d0900ea32dc160832b1a91016602c808d005201d466340598066026405f91ed025e04cc0d5808d00520cc422085f10b620f7424f82e30c8601641d980e70836597c43a88772392473c076860326ba07547ba816301f503b636b84ea81cf03b469340bf888200cc04c85f1011a00a409a841b017e0cac698853308da21d48e294c7093e366205fc1ab017e0ed40738135817e11040d5808d00520cc40198cf102b60ed42478879010607740c68cff0656338c52286bb1a4d02fe04680291bd9026619580bf00ea0234014880101320cc409a80a1190904d605f8075011a00a4400809903560cc405082df02ae347a04cc0bf00ea00a40468331183a30346358441013102fe014808d066a31540148331011a0cd46848dd103560c5440791c900ea32dc05f8dd92dba36841958d4907a20ab43778354817f00cc014808d066a06ac03a8cb7039e1aec6d081c7031a18d405f40e78bd20fca066cf6d03ca3dca060c0cd0182079c0f28f90819b454c7c7801d22c101667b58059215903067c5816b22a902362ce803280b3079c854403fa1aa0ba40d7858b219500e682e81e720a900a62b881ab066200e40468029007e033401985b10b520cc40468643035600e40c7857100ea03040e7903502f63c7493e8058818306ac0e78075006603041718169206a19e40c340cd806616c42d483310c8604d41dd80cd21ae43040f2829d21c10336014808d007215c40d58331007f00fc06b97d101da472443a88ca805315c403a81ab039e00cc35d81c70072063c1988643017e0cc40468643018a15c403a81ab039e00cc35d81c7037600e40c780292069031601985f123da04cc24f4029afa2207440880cd2e5600a205fc03f206902360628335065606ac01c803306620cb40c7857101ce16a405f8c1d1856023462c40e78356073c03a83350066) (q (ReplayFast.packedGroup 6 0x94292829f0e16239491a81790636038201bc00b00ee001c03481410dfa012a006c077000e01a4014913d1f0e0074895400b8006001c034803d005257541f2800b001a07b42d2807702fd00362db803c8017001c034843107ca00a4a30885108060b1437d982d0b6e11bc2d28431000e01a4a5f95d500524f04095807100ee001c0348029013a02140e082a9247a290c32a825c800701dc00380690052002c01e83d3001a000c2d28017013a0a9c1548037004900361e9808b00ee001c0348029061a169437d8071001a03f407b8e59047e539a006c071000e01a401486fb061a007c00680dd240a05f2006c5ed000e01a4038830d01c20b040bc400b81da00f40458077000e01a401483e7013a0a9c154825f047e002c00686fb00e2007c02c8275024609dc13580fd05160fd4a254059803e39640be818501ee087411a400d80ea002e00380690116007c006800b04020164035817c80170f9c045800d0102001c034808900160084006821f0362001c03481732406241c48891c90fce212406f835d016e50bc166408987ce022c0068081000e01a4014809d00ee51d400683e70112087c0b992030dae241c48791c910961f9442480df026d022600380690052027403b9475027205e2040c08b003e001c0348029040a098c0b3800a801b001c034802907ce007c37d8071297e105c1fe85ed001a08140c2808104a90036003806900520f9c37d85ed297e0ff420b8071003e00341178235042a020636b82d909690036003806900520f9c37d949d297e0ff42298071003e003408680f7035a480c483891123921f9c42480df06ba02dca1785af0471003600f800700d200a4a1985ff1232247c8e78823240605f404081cb001a2122042c077000e01a4014809d0fb5020e00f804c80af000c02b4081803e05f40c2819b046901de3c580568007000c3e54075800e01a402580010152022c00f806b014e005c13b8173050a083c11a406b803e480c48391c900d60b24100406b803e0a540504067803e080c0d686e9041101963ab978880b7007c02d405f83de02fc10f405d803e01342e7822080b7080c1b18cc480b316542a8800a809700c4025803d003e107c02680611332025a02bc00700d2015601490a6809f23e400793908097001c3e58069004200a402b4037800e01a429888fb0c860a7c45880fe804b16bc2db8054803f001c0c54017800e03ba00ac0290092013a008c2af002a0a6a006c0df084607cc19d92d90e8a50cc1c9891904be1a948e78317240609da003c011007a003400380710116016412b400d800e01c414f8643021e07fc05e80d91f95001e018801f010a02ac232810f0f96003410b803708ca07c40878011007a001c045841d075e5d5443b8811239e21d442c843d067607cc0d191eb2ada578cb9295550466210c369815d02a202e400b82b50faa1f641b0819d0e8e220200bc8112aaa02e4b92815102ba473c8f5872d0e5217b442c833b03e6038c0cb85750e8e15cc03240118022085c00b4011802200c408780250346012c0c880368097007c008802d07d203ac43c8083027600dc21e85ad04cd00b60e780db076a005410140178022043c00680b10023043c0128011002e00b408580eb01161ff4af1880f238a012c06e92d502f9012e00f81cf00ea400c00a84550b924f1a016c10f036e1f1407a801101d6022c087802503461ff4af1880f238a076c19780f6802f007c00880eb00ea022c08780250346073c10b818f002e03d42f68e62802f40a40339002802300940e78017002200b40f081c7205100960dc804d03e20094000804b08a20f34087805b01ea11ec217832080b7085c17c805c809707c4016c0110de500960128001012d00960f8801f039e00942cc8192804b5c1c00f81cf0b32009401640118096043c0089419016e01ac0d1805b00be03d202dc05b0022016401e806b28320354025801703d203d4197810f0346071c03b80810f923d8a040c1911962027c0f5895e80ef0cbc087969c80d71674008405f81ca3d74b47405b8b62004202cc5b50023004400f810f000e575407a8313002e016c02597070b4607ac08f87fb239e3aec0574011862603d4b83801f002e0cbc02d82f9021e06dc03b80110f8a3f8c07b80bb0359012e02f810f0122001c01e81890346005c0ff804b031e007c18e861b0b5a3312025c081002e0244087800700b205ec025805f0652007c0359689011901aec16847f25e10166035845106f2017c0878091000e005c02c80818de601ae00b805f021e0244003804b03c2071c0d1843100d603d403b831300b6394c0db97072056180410d87c501ee19d412a406b803e00f40c4810f034601ac061944f035901ae0e381e1007a161c1d885ad289e022412a404b8102017c0878091000e00f40c486bf00d616b40d1801703fe012c18e861b1989012e02f810f01020244003803d03120cbc35f806b0862513c2d681a3002e18040c7804b01be086c40e8823239e247c057943329861b94044953500b90226061861b0491012e0878091000e00f40c483e301020cbc27780892936120c0fb809908a64944081804b0329026602f810f0122001c01e81a3031e02040c486bf00d616b400b853b08a2071c76b802c812316942d081890079004600b80112f0a5a240c1408d853e190c02d8fec80ef) (ReplayFast.packedGroup 6 0x68c00b803d009200e43bd802f0aee42ac0e981d520123dbc14684f1074e01b4027d38705c90126016903d007300240018049007200b408c40238312008a01cc00d0006012c00b93df002605ec9aa81f9009e140c008802100b600b4025804d00720202027c04b002e000c00693df02f607e4009935504fe116c010805b009a0a34032850301050126004800301e21e2c0b740098006012c00b804d27de0024024804e80a712dc81e404f807a0eec0cc404982f61292004c05300b601bc001800908b6487448180110a06013a004c003009a002400b800300a6003402d805f0092240202fc053005a000c02693f50096005c15282a900be021c9c381c925c601aa043c02d2b2655cc3c9405f8616017a029c017010e000c044804900a601a2044c003009a1292043c02900060134084406f80de005c4018003009a4fd4025807880f700a4150407983f2071c1ff840d06da395471f8e6f12f239fa037c1fb03f2000c02693f50096005c03c817b00de0714bd4807b054901e6203840d074a1ddc755407580f2416a023c073271a23ec02340438086001c32540158022523c00a406ba3ce1e4a034c03d00b3001c02c8f70807315ac0948792803b01d401c801d02d6414a031c33f11f65324b8c405d801a00a40ec4059a016075c8564057805201a201bc03700ae01640d790d6806f00dc866405980b21e2c7db405980ae00dc02c8fa71f5a06847d8405980b205ac0d7919080b346540de918a80af00b4878404f8042016c2ef8087133619142514015804201f40448091039e005201bd0f1005a3dd401b81e721ad00fe3c5800a806f023401b8f271dfa19dc0474037811a3a6401b84ff2182017474c80971162142428388fb0bba013c04a8062806f00dc045808d2306139482b8017007a07543c88092806f00ec045808d1d32016401b806b10c6002401f8056806f3a642ee80370aae177a02cc8b1011a1444287805911f61774027856327de018e8808ff9234244848d1902300c6479477c40598116023425d97eb00b24fbc02b800920460744832408d811a022e0458f9c812f576c01d84ff0ab5025601d84ff0ab9022e04588fb1f0a386c74c88b127de17747be8f53006e158c2ab803b0a2a3ed42ef8f451df2143c41383231f65023674c816b2182015c04588fb11624fbc2ee80370ac6155c048901f03a20232048c03b09fe0202046c16b095a3a64790911920e6467c0cf85151df21aa47fb8827233a478c9f9408b80ae162c9f782ea80af00f402b80f88113008402d931509fe020401e8057256d02160429146810f00dc02d8557010102168a087012295020e95b80818022177a03cd05902e2418a022c045007901de85690af03ca42a203acf5f1eb607947b04015829614242828904800300542a280c900961e2c0518000802b0054003802d009a1e2c47881a8802b00340148545002a012c25f807300f204f200ac0150f16000200ac015262d00ce014938d096604f2000c033000101c60d3800080d70a4c0004069852e0002033c34b000101862b4800080bf390c000405db062000202dc625000101662cb800080af16ac000404d8b520002025c59d000100ee3028000806f17bc00040318c660002016c631000100963168000804318ac000401f8be2000200bc5b50001004600085b100fd0036299800080174c2c000400783d6008a002d1b30001000e2d880018002004496a800a80030384008800b000e01a4010808b07165424000800300c21fdc01d4001800e01a4008800b0042022c067982d00020e2c00f8003039e005c06892532852171c00683b9010600a413281ad031a531c48f800510460e043c78717247a4f3c06f8749012900860418001002e002c16180070042078c18081ac8043020c00180010ffa203c8e28020802300c4000801f012e107c00880e10d5a180c02640118002004402580170016000c0e7801f000e01a4012805b02c2021a012c001012e012cbb2800a801b0004005800700d200a40168243001a1194025809700ae107c21b80cf0d5a0384909942924ba1b442f0960e801b00b400080170016000c0e7800700d20094006821f0222017c0c780570dd2058408a400d804a00b40008003039e007c0038069061a003401b880f239247140d295b1298e048a01bc00b004a001c034838b01160c340168017000600dc0c780f2806f000400b80030ffa019a016c001002e002c001801f000e01a4086822f0406186c3d68cc5040a00b44ae8200805b007c00380170002002c00181cf00d20044a8480868003001c034800b00b21c5400080170006007c02e8201005a00da02ec00700d2002c02c8715006201ac212800100060ed402e406b8002002c02c800700d21c5400b800303620cb40d940598002009201bc41f00b9009600181cf003e071c0f0800700d200a4814401787ba002c03b800700d200a412595df002e02dc06781310116046c3cc4021a98e025a00bc00b0866001c034802909350036225844f01f9002e00380690052095a001c03d07ce000c03b800700d200a404e82a9001a5104a00800a801b001c0348029013a01dc15480172602002e0038069005201dc04e800b002e190c0ac829f000e01a4298800c8017001c0348021000e190c14f86e5001601dc0348029228e1f2c00083e7013a0aa41538037047e))) (q (ReplayFast.packedGroup 5 0xc003800f0002006c25f85070f1e1e442a28084801f000c0108007009a005c02580010016016c00780110122141c3c787910a92191432986d9010900460fe81f703f60114ac88026801f13fc009800f2e7a39e4040400b8042003414c80a309c619340098e79001315240484007800e00043bf802f001a1e3c02580530345001e00680010f22000c0258017009a001c096800903921292004c3d10001001e000800300960f4413f40018012000c0258017009a00f401a88fb003a00040038021004a007c00583a900e6028c3c9864d0c821cec008807703a6045c8034011a6a60dac03d400b818207540668f70800f004400e8001006a005c01e80030096001c016800b003200a2016c03d024a14240274029800e00740008035002e00f40cc802d001739fc0ea8e06800f001c3bb800a800f00fc00e80010006012c01a88fb002e00f4014803100ae000c00e8009002e00f400080c103aa001c7b84031874e0b92014c003009600d447d801d074e00440008017007a013417280a30c9a00ec0fc82271c32145436d980e803b000c014807f003900a6001803509ca012c02680310052017400340318006005c01a801509ca00240d480298006012c01a8231002e005427280252fd6190498a804d26be1e4c39d938109ce0e84031845b00aa0d0a00ec003006a00ec0269315256e005ca4785150bbe13f400e8003002e00d400a84e5009608c4bf5802926f64f7a014c029042100760018017006a0054272804b00fa23ec01e804d00ba0a9402c814500a2009a000c035002e00f4001804b009a00049c688f9003e004400e81f72b2203a200fc003009600d447c938d002e013400f80212b2200cc034401d80021e2c01d8031003300d4001804b11f200649c68787002e00f4026800d033213fc04895910dfe01c4390843528d258d2000c035002e00f40048003000200740cc8e55005b0044010805b005a012c02684ff012201c40a394b70225000601a80030096005c0268073024a0004006802109e2138c0238291002601e4b9e80908003000c01a804b00e64c6c01c80030002418c0f290668003000c000804120ba4184380905e808307948194039801240b201ac009000600e401a80490f1601d401c804b0082068c70c804b00921dec01a8039002e00f4004805f05c9010600b803d031e06440328ca90092000c00480350f1601040248017007a01843c580350072000c0268e1900850196024877b006a00e4004805f874e1e2c001805e80c301243c5877b006a00e400b803d0012000c025806105ca0e9c02fc28d0081012601a8009000603c201ac02d0012000c01a804b001a) (q (ReplayFast.packedGroup 2 0x1602680170096000c0008007001600840078011001a0b9ca118545000a12fcac8801b008a0022006c003009a005c0258001000e002c0068507007a1e3c3c8802305563dca008c0010efe001c2838067002e000c00a8509270e00f4026804b001600341d681a30c8600dc06b8e5b018e0624015400f8096) (ReplayFast.packedGroup 1 0xa00043c787910006012c026800721be43a40f2816b218e137c7bd4007800a00043c787910006437c87481a121a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38661 : (runProg 6 (evenMask 217) (s38661,get4 s38661 0) p38661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R (R Z7188 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),Z4322,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),Z5060,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z5960,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z141,Z3620,(R (R (R Z7411 u16 16) u24 24) u80 80),Z141⟩,⟨(R u84 Z1016 84),Z4510,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1656 u80 80),(R (R Z5213 u38 38) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3861,Z7552,(R u103 Z341 103)⟩,⟨(R Z1169 u24 24),Z4744,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2006 103),Z5449,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2841 56),Z6560,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z508,Z4100,(R Z7747 u64 64),Z508⟩,⟨Z1370,Z4907,Z1370,Z1370⟩,⟨(R u108 Z2218 108),Z5607,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3089 124),Z6809,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R Z7271 u64 64),(R u65 Z28 65)⟩,⟨Z750,Z4372,Z750,Z750⟩,⟨(R u29 Z1505 29),Z5096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6024,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3703,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u84 Z186 84)⟩,⟨(R u84 Z1037 84),Z4550,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1758,Z5242,Z1758,Z1758⟩,⟨(R u113 Z2603 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3886,Z7618,(R (R Z379 u16 16) u24 24)⟩,⟨Z1200,(R (R Z4775 u38 38) u102 102),Z1200,Z1200⟩,⟨(R u103 Z2028 103),Z5489,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2939 113),Z6612,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z536,Z4142,Z7833,Z536⟩,⟨Z1407,Z4936,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5657,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6847 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7323,(R u1 Z45 1)⟩,⟨(R Z904 u20 20),Z4418,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5126,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,(R (R Z7448 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1091,(R (R Z4601 u38 38) u102 102),Z1091,Z1091⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4027,(R (R Z7677 u24 24) u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z4819,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5531,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,(R (R Z6716 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z558,Z4193,Z558,Z558⟩,⟨Z1440,Z4973,Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z5697,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3263,(R (R Z6933 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,Z7373,(R u1 Z99 1)⟩,⟨Z953,Z4451,Z953,Z953⟩,⟨(R u93 Z1594 93),Z5156,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z302,Z3823,(R (R Z7474 u16 16) u80 80),Z302⟩,⟨Z1134,Z4676,Z1134,Z1134⟩,⟨(R u108 Z1849 108),Z5424,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6504,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z478,Z4071,Z7706,Z478⟩,⟨Z1328,(R (R Z4850 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u108 Z2175 108),Z5567,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3035 124),Z6773,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4219 u38 38) u102 102),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u84 Z1456 84),Z5007,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2329,(R (R Z5756 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3331,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R (R Z7193 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z714,(R (R Z4334 u38 38) u102 102),Z714,Z714⟩,⟨(R u93 Z1492 93),(R (R Z5064 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3642,(R (R Z7415 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z1021 84),(R (R Z4517 u38 38) u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5221,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z6313 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z345 103),Z3874,(R (R Z7577 u24 24) u64 64),(R u103 Z345 103)⟩,⟨(R Z1173 u24 24),Z4753,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2010 103),Z5458,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6570,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z512,Z4104,Z7770,Z512⟩,⟨Z1378,Z4911,Z1378,Z1378⟩,⟨(R u108 Z2223 108),Z5612,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6828 u24 24) u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R (R Z7295 u16 16) u24 24) u80 80),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),Z4382,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5103,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2469,Z6060,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z200 1),Z3715,(R (R Z7434 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u84 Z1041 84),(R (R Z4556 u38 38) u102 102),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1762,(R (R Z5249 u38 38) u102 102),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z385,Z3976,(R Z7644 u24 24),Z385⟩,⟨(R u84 Z1232 84),Z4799,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2048,Z5502,Z2048,Z2048⟩,⟨(R u62 Z2953 62),Z6660,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z542,(R (R Z4154 u38 38) u102 102),Z542,Z542⟩,⟨Z1411,Z4955,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5665,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6855 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R Z7338 u24 24),(R u65 Z65 65)⟩,⟨Z908,Z4424,Z908,Z908⟩,⟨(R u29 Z1566 29),Z5131,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6200,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3764,(R (R Z7453 u16 16) u80 80),Z281⟩,⟨Z1105,(R (R Z4618 u38 38) u102 102),Z1105,Z1105⟩,⟨Z1824,(R (R Z5280 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z6448 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,(R Z7682 u24 24),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z4827,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5536,Z2133,Z2133⟩,⟨(R Z3020 u60 60),Z6750,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z562,Z4202,Z562,Z562⟩,⟨(R u84 Z1444 84),Z4980,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),(R (R Z5718 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3309 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R (R Z7398 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z958 u20 20),Z4468,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5164 u38 38) u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2527 49),Z6288,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z317,Z3830,(R (R (R Z7478 u16 16) u64 64) u80 80),Z317⟩,⟨Z1138,Z4706,Z1138,Z1138⟩,⟨Z1854,Z5432,Z1854,Z1854⟩,⟨(R u56 Z2791 56),Z6524,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z491,Z4076,Z7718,Z491⟩,⟨Z1350,(R (R Z4859 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2179,Z5580,Z2179,Z2179⟩,⟨Z3043,(R (R (R Z6781 u16 16) u24 24) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R u108 Z600 108),Z4230,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1468 29),Z5015,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5774,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,(R (R Z7074 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R (R Z7199 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z4345,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5072,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5988,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3652,(R (R Z7421 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u84 Z1027 84),Z4526,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5229,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3878,(R Z7587 u64 64),Z354⟩,⟨Z1184,Z4761,Z1184,Z1184⟩,⟨(R u103 Z2016 103),Z5466,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2895 49),Z6584,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4122,Z7782,Z522⟩,⟨Z1383,Z4920,Z1383,Z1383⟩,⟨Z2231,(R (R Z5624 u38 38) u102 102),Z2231,Z2231⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6833,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R (R Z7299 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4387 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z5109,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 Z2478 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R (R Z7439 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1056 29),Z4569,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1787 u39 39),Z5257,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z6368,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z4002,(R Z7661 u24 24),Z392⟩,⟨(R u84 Z1239 84),(R (R Z4804 u38 38) u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2063 103),Z5515,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2970 u60 60),Z6673,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,⟨Z1416,Z4960,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5673 u38 38) u102 102),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3244,Z6869,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R Z7352 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z923 84),Z4430,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),(R (R Z5139 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6228,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3771,(R (R Z7459 u16 16) u80 80),Z290⟩,⟨(R Z1118 u24 24),Z4654,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1831,Z5297,Z1831,Z1831⟩,⟨Z2734,(R Z6464 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z465,Z4052,Z7688,Z465⟩,⟨Z1310,Z4833,Z1310,Z1310⟩,⟨(R Z2157 u44 44),Z5544,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3024 u60 60),Z6758,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z567,Z4207,Z567,Z567⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4986,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2318 109),Z5732,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R (R Z7402 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z967 84),Z4476,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5178,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3848,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z330 103)⟩,⟨Z1144,Z4734,Z1144,Z1144⟩,⟨(R u108 Z1862 108),Z5437,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u103 Z2827 103),Z6536,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z498,Z4081,(R Z7726 u64 64),Z498⟩,⟨Z1356,(R (R Z4871 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨(R u124 Z3080 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4235,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5024 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),(R (R Z5801 u38 38) u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,(R (R Z7080 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7233 u24 24),(R u65 Z24 65)⟩,⟨(R Z745 u16 16),Z4350,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5091,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6008,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3665,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1032 84),Z4533,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1726,Z5236,Z1726,Z1726⟩,⟨(R u49 Z2589 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3882,Z7607,(R (R Z374 u16 16) u24 24)⟩,⟨Z1196,Z4771,Z1196,Z1196⟩,⟨(R u103 Z2024 103),(R (R Z5475 u38 38) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2913 49),Z6596,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z530,Z4132,Z7806,Z530⟩,⟨Z1396,Z4927,Z1396,Z1396⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5642,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6840,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R (R Z7304 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4399,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1552 u126 126),Z5117,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2496 49),Z6148,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z249,Z3739,(R (R (R Z7443 u16 16) u64 64) u80 80),Z249⟩,⟨(R u93 Z1076 93),(R (R Z4596 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5263,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6412,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4013 u38 38) u102 102),(R Z7665 u24 24),(R Z401 u80 80)⟩,⟨Z1254,Z4813,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z5523 u38 38) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z6692,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z554,Z4171,Z554,Z554⟩,⟨(R Z1436 u60 60),Z4967,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u108 Z2290 108),Z5687,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3258,(R Z6880 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7361 u64 64),(R u1 Z89 1)⟩,⟨Z927,Z4446,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5147,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6244,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3794,(R (R Z7464 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1127,Z4671,Z1127,Z1127⟩,⟨Z1845,Z5418,Z1845,Z1845⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6480 u24 24),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z473,Z4062,Z7697,Z473⟩,⟨Z1321,Z4842,Z1321,Z1321⟩,⟨(R u108 Z2166 108),(R (R Z5553 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3030 124),Z6766,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4212,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1452 124),Z5001,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7053 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7407 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),Z4490,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1650,Z5209,Z1650,Z1650⟩,⟨(R u113 Z2552 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z334,Z3854,(R (R (R Z7487 u16 16) u64 64) u80 80),Z334⟩,⟨Z1148,Z4739,Z1148,Z1148⟩,⟨(R (R Z1894 u38 38) u39 39),Z5444,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2831,Z6546,Z2831,Z2831⟩⟩,⟨⟨Z503,(R (R Z4088 u38 38) u102 102),Z7736,Z503⟩,⟨Z1360,Z4889,Z1360,Z1360⟩,⟨(R Z2210 u44 44),(R (R Z5599 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3085 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4313,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5046,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z5838,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3392,Z7158,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z5 1)⟩,⟨(R Z694 u16 16),Z4326,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5061,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z5964,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z146,Z3633,(R (R Z7412 u16 16) u80 80),Z146⟩,⟨(R u84 Z1018 84),Z4511,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1657 u80 80),Z5215,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R Z7567 u24 24),(R u103 Z342 103)⟩,⟨(R Z1170 u24 24),Z4746,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2007 103),Z5453,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2843 56),Z6561,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z509,Z4101,Z7754,Z509⟩,⟨Z1374,Z4908,Z1374,Z1374⟩,⟨(R u108 Z2219 108),(R (R Z5608 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6810,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7278,(R u65 Z29 65)⟩,⟨Z767,Z4374,Z767,Z767⟩,⟨(R u29 Z1506 29),Z5097,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6028 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z3707,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),Z4552,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1759 u102 102),Z5246,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z3919,(R Z7638 u24 24),Z380⟩,⟨(R u84 Z1228 84),Z4777,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2029 103),Z5493,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2942,Z6616,Z2942,Z2942⟩⟩,⟨⟨Z537,Z4143,Z7834,Z537⟩,⟨Z1408,Z4952,Z1408,Z1408⟩,⟨(R u108 Z2277 108),Z5658,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6848,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7324,(R u65 Z62 65)⟩,⟨(R Z905 u20 20),Z4420,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),Z5127,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3761,(R (R Z7450 u16 16) u80 80),(R Z272 u38 38)⟩,⟨Z1095,(R (R Z4602 u38 38) u102 102),Z1095,Z1095⟩,⟨Z1819,Z5272,Z1819,Z1819⟩,⟨(R u49 Z2688 49),Z6436,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4028,(R Z7678 u24 24),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),Z4821,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5532,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3017,(R (R Z6733 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z559,Z4194,Z559,Z559⟩,⟨(R u84 Z1441 84),Z4974,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2305 45),Z5701,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3296 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R Z7376 u64 64),(R u1 Z100 1)⟩,⟨Z954,Z4452,Z954,Z954⟩,⟨(R u93 Z1595 93),(R (R Z5158 u38 38) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6276,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,Z3826,(R (R Z7475 u16 16) u80 80),Z305⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨Z1851,Z5425,Z1851,Z1851⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6512,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z483,Z4072,Z7707,Z483⟩,⟨Z1330,Z4852,Z1330,Z1330⟩,⟨(R u108 Z2176 108),Z5571,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3037,(R Z6778 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z593,(R (R Z4220 u38 38) u102 102),Z593,Z593⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5011,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2330 45),(R (R Z5760 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z7071 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R (R Z7194 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z715,(R (R Z4335 u38 38) u102 102),Z715,Z715⟩,⟨(R u93 Z1493 93),Z5066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5976,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3644,(R (R Z7417 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),(R (R Z4518 u38 38) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5223,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3875,Z7578,(R u103 Z346 103)⟩,⟨Z1180,Z4755,Z1180,Z1180⟩,⟨(R u103 Z2011 103),Z5459,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6572,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z513,Z4118,Z7771,Z513⟩,⟨Z1380,(R (R Z4912 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u108 Z2224 108),Z5616,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6829,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7296 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),Z4384,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5104,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u108 Z2472 108),Z6080,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,(R (R Z7435 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1042,Z4564,Z1042,Z1042⟩,⟨(R Z1763 u102 102),Z5251,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2614 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3989,(R Z7647 u24 24),Z386⟩,⟨(R u84 Z1233 84),Z4800,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u56 Z2049 56),Z5509,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 Z2963 62),Z6664,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z543,(R (R Z4155 u38 38) u102 102),Z543,Z543⟩,⟨Z1412,Z4956,Z1412,Z1412⟩,⟨(R u108 Z2281 108),Z5666,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6857,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R Z7339 u24 24),(R u65 Z66 65)⟩,⟨(R u84 Z920 84),Z4426,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),Z5132,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6216,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z3765,(R (R Z7455 u16 16) u80 80),Z284⟩,⟨Z1114,(R (R Z4619 u38 38) u102 102),Z1114,Z1114⟩,⟨Z1825,(R (R Z5284 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R Z6452 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R (R Z7684 u24 24) u64 64),(R u65 Z447 65)⟩,⟨Z1304,Z4828,Z1304,Z1304⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨(R Z3021 u60 60),Z6753,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z563,Z4203,Z563,Z563⟩,⟨Z1445,Z4981,Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z5719 u38 38) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6941 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),Z4470,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5172,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6292 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3842,(R (R Z7479 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1139,Z4707,Z1139,Z1139⟩,⟨(R u108 Z1855 108),Z5433,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2792 56),Z6528,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z492,Z4078,Z7719,Z492⟩,⟨Z1353,Z4861,Z1353,Z1353⟩,⟨Z2180,Z5587,Z2180,Z2180⟩,⟨Z3044,(R (R Z6782 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u108 Z601 108),Z4231,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1470 29),Z5020,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z5782,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,(R (R Z7076 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R (R Z7200 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z4346,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),Z5088,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5992,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3654,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z1028 84),Z4527,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5230,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z3879,Z7589,Z357⟩,⟨Z1190,Z4763,Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z5467,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2902 49),Z6588,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z524,Z4123,(R Z7790 u64 64),Z524⟩,⟨Z1386,Z4923,Z1386,Z1386⟩,⟨Z2235,Z5632,Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z6834,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R (R Z7301 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4388 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5110,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R (R Z6112 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R (R Z7440 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),Z4588,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),Z5258,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z6384,Z2626,Z2626⟩⟩,⟨⟨Z395,Z4004,(R Z7662 u24 24),Z395⟩,⟨Z1241,Z4806,Z1241,Z1241⟩,⟨(R u103 Z2065 103),Z5516,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z2975 124),Z6676,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,⟨Z1419,Z4961,Z1419,Z1419⟩,⟨(R u108 Z2286 108),(R (R Z5674 u38 38) u102 102),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3246,Z6874,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z7354,(R u65 Z70 65)⟩,⟨(R u84 Z924 84),(R (R Z4434 u38 38) u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),Z5141,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z294,Z3773,(R (R (R Z7460 u16 16) u64 64) u80 80),Z294⟩,⟨(R Z1119 u24 24),Z4655,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6472 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z466,Z4054,Z7689,Z466⟩,⟨Z1311,Z4837,Z1311,Z1311⟩,⟨(R Z2158 u44 44),Z5546,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3026 124),Z6759,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z568,Z4208,Z568,Z568⟩,⟨(R u124 Z1449 124),Z4991,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),Z5733,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R (R Z6981 u24 24) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R (R Z7403 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z968 84),(R (R Z4478 u38 38) u102 102),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1641,Z5182,Z1641,Z1641⟩,⟨(R u113 Z2549 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,Z3849,(R (R Z7484 u16 16) u80 80),Z331⟩,⟨Z1145,Z4736,Z1145,Z1145⟩,⟨Z1863,Z5438,Z1863,Z1863⟩,⟨Z2828,Z6537,Z2828,Z2828⟩⟩,⟨⟨Z499,(R (R Z4085 u38 38) u102 102),(R Z7729 u64 64),Z499⟩,⟨Z1357,(R (R Z4875 u38 38) u102 102),Z1357,Z1357⟩,⟨Z2205,Z5593,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4250,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),(R (R Z5028 u38 38) u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R (R Z5802 u38 38) u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3372,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R (R Z7237 u24 24) u64 64),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4351,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5092,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6012,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u84 Z181 84),Z3668,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z1033 84),Z4534,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1735 u38 38),Z5237,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2590 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3883,Z7609,(R Z375 u16 16)⟩,⟨Z1197,Z4772,Z1197,Z1197⟩,⟨(R u103 Z2025 103),(R (R Z5476 u38 38) u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),(R Z6600 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4134,(R Z7807 u64 64),Z531⟩,⟨Z1400,(R (R Z4928 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u108 Z2272 108),Z5646,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6842,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R (R Z7305 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4400,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R (R Z5118 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6172,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z258,Z3756,(R (R Z7444 u16 16) u80 80),Z258⟩,⟨(R u93 Z1077 93),(R (R Z4598 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z5267,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2668 124),Z6416,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z402,(R (R Z4014 u38 38) u102 102),(R (R Z7666 u24 24) u64 64),Z402⟩,⟨(R u29 Z1255 29),Z4814,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z5525,Z2107,Z2107⟩,⟨(R Z2997 u126 126),Z6696,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z555,Z4172,Z555,Z555⟩,⟨(R (R Z1437 u20 20) u60 60),Z4969,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z5688,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3259,(R (R Z6886 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R Z7369 u64 64),(R u1 Z90 1)⟩,⟨Z929,Z4448,Z929,Z929⟩,⟨(R u93 Z1591 93),(R (R Z5148 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6252,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3797,(R (R Z7465 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1128,Z4672,Z1128,Z1128⟩,⟨(R u108 Z1846 108),Z5419,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6488 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z475,Z4066,Z7699,Z475⟩,⟨Z1322,Z4844,Z1322,Z1322⟩,⟨Z2170,(R (R Z5554 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u124 Z3031 124),Z6769,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4215,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u84 Z1453 84),(R (R Z5003 u38 38) u102 102),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2323 109),Z5746,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R Z7056 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R (R Z7408 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z979,Z4492,Z979,Z979⟩,⟨(R Z1653 u80 80),Z5210,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3855,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z335 103)⟩,⟨Z1160,Z4740,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5445 u38 38) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),Z6548,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z504,Z4094,(R Z7740 u64 64),Z504⟩,⟨Z1362,Z4897,Z1362,Z1362⟩,⟨(R Z2211 u44 44),Z5601,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4314,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5050,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z5842,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3393,(R Z7166 u64 64),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R (R Z7191 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z695 u16 16),Z4330,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z5062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5968,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z148,Z3637,(R (R Z7413 u16 16) u80 80),Z148⟩,⟨(R u84 Z1019 84),Z4512,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1658 u80 80),Z5216,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3868,(R Z7573 u24 24),Z343⟩,⟨(R Z1171 u24 24),Z4750,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2008 103),(R (R Z5455 u38 38) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2846 56),Z6564,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z510,Z4102,Z7759,Z510⟩,⟨Z1375,Z4909,Z1375,Z1375⟩,⟨(R u108 Z2220 108),Z5610,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3091 124),Z6813,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R Z7293 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z4376,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5101,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2466 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z189,Z3708,(R (R (R Z7432 u16 16) u24 24) u80 80),Z189⟩,⟨(R u84 Z1039 84),(R (R Z4553 u38 38) u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1760 u102 102),Z5247,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3973,(R Z7641 u24 24),Z382⟩,⟨Z1229,Z4779,Z1229,Z1229⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨Z2946,Z6620,Z2946,Z2946⟩⟩,⟨⟨Z539,Z4146,(R Z7836 u64 64),Z539⟩,⟨Z1409,Z4953,Z1409,Z1409⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5662,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R Z7332 u24 24),(R u65 Z63 65)⟩,⟨(R Z906 u20 20),Z4422,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3762,(R (R Z7451 u16 16) u80 80),Z275⟩,⟨Z1101,(R (R Z4603 u38 38) u102 102),Z1101,Z1101⟩,⟨Z1821,(R (R Z5278 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6440,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4030,(R Z7679 u24 24),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z4825,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z5533 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨Z560,Z4198,Z560,Z560⟩,⟨Z1442,Z4978,Z1442,Z1442⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5708 u38 38) u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z3297 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3586,Z7383,(R u1 Z101 1)⟩,⟨Z955,Z4466,Z955,Z955⟩,⟨Z1606,(R (R Z5159 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6280,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3827,(R (R Z7476 u16 16) u80 80),Z308⟩,⟨Z1136,Z4692,Z1136,Z1136⟩,⟨(R u108 Z1852 108),Z5426,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2787,Z6516,Z2787,Z2787⟩⟩,⟨⟨Z486,Z4074,Z7708,Z486⟩,⟨Z1341,Z4854,Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z5572,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3038,(R (R Z6779 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z594,Z4226,Z594,Z594⟩,⟨(R u124 Z1458 124),(R (R Z5012 u38 38) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5769,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3335,(R (R Z7072 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R (R Z7196 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z718 u80 80),(R (R Z4336 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5067,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z5980,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3649,(R (R Z7418 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z4519 u38 38) u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5226 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3876,Z7580,Z347⟩,⟨Z1181,Z4757,Z1181,Z1181⟩,⟨(R u103 Z2013 103),Z5463,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6578,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z518,Z4119,Z7774,Z518⟩,⟨Z1381,Z4915,Z1381,Z1381⟩,⟨(R u108 Z2225 108),(R (R Z5619 u38 38) u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3096 124),Z6830,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z7297 u16 16) u80 80),Z35⟩,⟨Z776,(R (R Z4385 u38 38) u102 102),Z776,Z776⟩,⟨(R u93 Z1527 93),(R (R Z5106 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2473 108),Z6084,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R (R Z7436 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4567,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5252,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z389,Z3990,(R (R Z7651 u24 24) u64 64),Z389⟩,⟨Z1235,Z4801,Z1235,Z1235⟩,⟨(R u56 Z2050 56),Z5510,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 Z2964 62),Z6668,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z544,(R (R Z4156 u38 38) u102 102),Z544,Z544⟩,⟨Z1413,(R (R Z4957 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5667,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3237 u61 61),Z6858,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R Z7341 u24 24),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),Z4427,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),Z5133,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6220,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3767,(R (R Z7456 u16 16) u80 80),Z285⟩,⟨(R Z1116 u24 24),(R (R Z4620 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1828,Z5292,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6456 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z4050,(R (R Z7686 u24 24) u64 64),Z455⟩,⟨Z1307,(R (R Z4829 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2146,Z5541,Z2146,Z2146⟩,⟨(R Z3022 u60 60),Z6754,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z564,Z4204,Z564,Z564⟩,⟨(R u124 Z1446 124),(R (R Z4982 u38 38) u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2316 109),(R (R Z5720 u38 38) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R Z6943 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R (R Z7400 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z960 u20 20),Z4471,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5173,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3843,(R (R Z7480 u16 16) u80 80),Z328⟩,⟨Z1142,Z4708,Z1142,Z1142⟩,⟨(R u108 Z1858 108),(R (R Z5434 u38 38) u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2794 56),Z6533,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z496,Z4079,(R Z7722 u64 64),Z496⟩,⟨Z1354,(R (R Z4869 u38 38) u102 102),Z1354,Z1354⟩,⟨Z2182,Z5588,Z2182,Z2182⟩,⟨Z3051,(R (R Z6783 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u108 Z606 108),Z4232,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1471 29),(R (R Z5022 u38 38) u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5796 u38 38) u102 102),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3352,(R (R Z7077 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z722,Z4347,Z722,Z722⟩,⟨(R u93 Z1499 93),Z5089,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z5996,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3656,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1029 84),Z4530,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5234,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z3880,Z7597,Z360⟩,⟨Z1193,Z4767,Z1193,Z1193⟩,⟨(R u103 Z2021 103),Z5468,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2907 49),Z6592,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z525,Z4124,Z7803,Z525⟩,⟨Z1392,Z4924,Z1392,Z1392⟩,⟨Z2241,Z5633,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R (R Z7302 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4394,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),Z6120,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3735,(R (R Z7441 u16 16) u80 80),Z244⟩,⟨Z1065,(R (R Z4594 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1789,(R (R Z5259 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2628,Z6392,Z2628,Z2628⟩⟩,⟨⟨Z398,Z4006,(R Z7663 u24 24),Z398⟩,⟨(R u84 Z1244 84),Z4808,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5520,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z2976 124),Z6680,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z550,Z4167,Z550,Z550⟩,⟨Z1425,Z4965,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z5675 u38 38) u102 102),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3254,Z6875,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,Z7356,(R u65 Z71 65)⟩,⟨(R u84 Z925 84),(R (R Z4435 u38 38) u102 102),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1582 93),Z5142,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3774,(R (R Z7462 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R Z1121 u24 24),Z4656,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5302,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6473 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z471,Z4055,Z7691,Z471⟩,⟨Z1316,Z4838,Z1316,Z1316⟩,⟨(R Z2159 u44 44),Z5550,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3028 124),Z6761,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z573,Z4210,Z573,Z573⟩,⟨(R u84 Z1450 84),(R (R Z4993 u38 38) u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),Z5737,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R Z6991 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R (R Z7405 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),Z4486,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1643,Z5186,Z1643,Z1643⟩,⟨(R u113 Z2550 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z3850,(R (R (R Z7485 u16 16) u64 64) u80 80),Z332⟩,⟨Z1146,Z4737,Z1146,Z1146⟩,⟨Z1867,Z5442,Z1867,Z1867⟩,⟨(R u103 Z2829 103),Z6538,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z501,(R (R Z4086 u38 38) u102 102),Z7733,Z501⟩,⟨Z1358,Z4884,Z1358,Z1358⟩,⟨Z2208,Z5597,Z2208,Z2208⟩,⟨(R u124 Z3083 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4251,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5037,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z5806 u38 38) u102 102),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3375,(R (R Z7117 u24 24) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7243,(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z4366,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5093 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6016,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z184 84),Z3670,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z1034 84),Z4535,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1736,(R (R Z5238 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3884,Z7610,(R (R Z377 u16 16) u24 24)⟩,⟨Z1198,Z4773,Z1198,Z1198⟩,⟨(R u103 Z2026 103),(R (R Z5480 u38 38) u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2933 113),Z6606,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z532,Z4136,Z7808,Z532⟩,⟨Z1402,Z4931,Z1402,Z1402⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z5654 u38 38) u102 102),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6843,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5121,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z261,Z3758,(R (R Z7445 u16 16) u80 80),Z261⟩,⟨(R u93 Z1082 93),(R (R Z4599 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R (R Z5268 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6420,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4015 u38 38) u102 102),(R Z7673 u24 24),(R Z404 u80 80)⟩,⟨Z1278,Z4815,Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z5526,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨Z556,Z4186,Z556,Z556⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z4970 u38 38) u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z5692,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3260,(R (R Z6917 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7371,(R u1 Z91 1)⟩,⟨Z934,Z4449,Z934,Z934⟩,⟨(R u93 Z1592 93),Z5150,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6256,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3799,(R (R Z7466 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1132,Z4674,Z1132,Z1132⟩,⟨Z1847,Z5421,Z1847,Z1847⟩,⟨(R (R Z2783 u102 102) u120 120),Z6496,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z476,Z4068,Z7700,Z476⟩,⟨Z1323,Z4848,Z1323,Z1323⟩,⟨Z2171,(R (R Z5558 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z6770,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4216,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5005,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2325 109),(R (R Z5754 u38 38) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R (R Z7068 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R (R Z7409 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z980,Z4494,Z980,Z980⟩,⟨Z1654,Z5211,Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R (R Z6305 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3856,(R (R Z7511 u24 24) u64 64),(R u103 Z336 103)⟩,⟨Z1161,Z4741,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5447,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),Z6552,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z506,Z4095,Z7742,Z506⟩,⟨Z1368,Z4904,Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z5602,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3087 124),Z6801,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4317,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5058,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z5846,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3394,(R Z7169 u64 64),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R (R Z7192 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z696,(R (R Z4333 u38 38) u102 102),Z696,Z696⟩,⟨(R u93 Z1491 93),Z5063,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z159,Z3639,(R (R Z7414 u16 16) u80 80),Z159⟩,⟨(R u84 Z1020 84),Z4516,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5217,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z6312 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z344 103),Z3873,(R Z7576 u24 24),(R u103 Z344 103)⟩,⟨(R Z1172 u24 24),Z4751,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2009 103),Z5457,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2852 56),(R Z6568 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z511,Z4103,(R Z7762 u64 64),Z511⟩,⟨Z1376,Z4910,Z1376,Z1376⟩,⟨(R u108 Z2222 108),Z5611,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6824 u24 24),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z7294 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z4378,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),Z5102,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2467 108),Z6052,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),(R (R Z4555 u38 38) u102 102),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1761 u102 102),Z5248,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z383,Z3975,(R (R Z7642 u24 24) u64 64),Z383⟩,⟨Z1230,Z4783,Z1230,Z1230⟩,⟨(R u56 Z2047 56),Z5498,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2952 62),Z6656,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z541,Z4152,(R Z7845 u64 64),Z541⟩,⟨Z1410,Z4954,Z1410,Z1410⟩,⟨(R u108 Z2279 108),(R (R Z5663 u38 38) u102 102),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6851,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R Z7335 u24 24),(R u65 Z64 65)⟩,⟨(R Z907 u20 20),Z4423,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5129 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6192,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3763,(R (R (R Z7452 u16 16) u64 64) u80 80),Z276⟩,⟨Z1102,(R (R Z4604 u38 38) u102 102),Z1102,Z1102⟩,⟨Z1822,(R (R Z5279 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6444,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4031,(R (R Z7681 u24 24) u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z4826,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5535,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3019,(R (R Z6749 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z561,Z4200,Z561,Z561⟩,⟨(R u124 Z1443 124),Z4979,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),Z5712,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,(R (R Z6938 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3587,(R Z7387 u64 64),(R u1 Z102 1)⟩,⟨(R Z957 u20 20),Z4467,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5160 u38 38) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2526 49),Z6284,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3829,(R (R Z7477 u16 16) u80 80),Z314⟩,⟨Z1137,Z4705,Z1137,Z1137⟩,⟨(R u108 Z1853 108),Z5430,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2789 56),Z6520,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z488,Z4075,(R Z7711 u64 64),Z488⟩,⟨Z1347,Z4858,Z1347,Z1347⟩,⟨(R u108 Z2178 108),Z5576,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3042,(R (R Z6780 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u108 Z595 108),Z4227,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5014,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2333 45),Z5773,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,(R (R Z7073 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R (R Z7197 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z4343,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),Z5068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z5984 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3651,(R (R Z7419 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u84 Z1026 84),(R (R Z4520 u38 38) u102 102),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5228,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z3877,Z7582,Z353⟩,⟨Z1183,(R (R Z4759 u38 38) u102 102),Z1183,Z1183⟩,⟨(R u103 Z2015 103),(R (R Z5464 u38 38) u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6580,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z519,Z4120,(R Z7775 u64 64),Z519⟩,⟨Z1382,Z4916,Z1382,Z1382⟩,⟨Z2230,(R (R Z5620 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6831,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R (R Z7298 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4386 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5108,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z6096,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R (R Z7438 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u29 Z1051 29),Z4568,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1786 u39 39),Z5253,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z6360,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,Z3998,(R Z7652 u24 24),Z391⟩,⟨(R u84 Z1238 84),Z4802,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2061 103),(R (R Z5512 u38 38) u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2965 62),(R Z6672 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z545,Z4162,Z545,Z545⟩,⟨Z1414,Z4959,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5671,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3242,(R Z6862 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R (R Z7342 u24 24) u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z922 84),Z4428,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1569 29),Z5137,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6224,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z287,Z3769,(R (R Z7458 u16 16) u80 80),Z287⟩,⟨(R Z1117 u24 24),Z4650,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,Z5293,Z1830,Z1830⟩,⟨Z2731,(R Z6460 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z459,Z4051,(R (R Z7687 u24 24) u64 64),Z459⟩,⟨Z1309,Z4831,Z1309,Z1309⟩,⟨Z2156,(R (R Z5542 u38 38) u102 102),Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6755,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z565,Z4206,Z565,Z565⟩,⟨(R u84 Z1447 84),Z4985,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),(R (R Z5724 u38 38) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R Z6944 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R (R Z7401 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z962,Z4472,Z962,Z962⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5177,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3847,(R (R Z7481 u16 16) u80 80),Z329⟩,⟨Z1143,Z4733,Z1143,Z1143⟩,⟨(R u108 Z1859 108),Z5436,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2796 56),Z6534,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z497,Z4080,Z7723,Z497⟩,⟨Z1355,(R (R Z4870 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2187,(R (R Z5589 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u124 Z3079 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4234,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1473 29),(R (R Z5023 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R (R Z5797 u38 38) u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R (R Z7078 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7219,(R u65 Z23 65)⟩,⟨Z724,Z4349,Z724,Z724⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨Z2435,Z6000,Z2435,Z2435⟩⟩,⟨⟨Z178,Z3660,(R (R (R Z7424 u16 16) u24 24) u80 80),Z178⟩,⟨(R u84 Z1031 84),Z4531,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1712,Z5235,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z6329 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3881,Z7606,Z366⟩,⟨Z1195,Z4769,Z1195,Z1195⟩,⟨(R u103 Z2022 103),(R (R Z5474 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2908 49),Z6593,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z529,Z4130,Z7805,Z529⟩,⟨Z1394,Z4926,Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z5638,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6839,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R (R Z7303 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4398,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),Z6140,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z247,Z3737,(R (R Z7442 u16 16) u80 80),Z247⟩,⟨(R u93 Z1070 93),(R (R Z4595 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5262,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6408,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z400 u80 80),Z4012,(R Z7664 u24 24),(R Z400 u80 80)⟩,⟨(R Z1251 u120 120),Z4812,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2083,Z5522,Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R Z6688 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z551,Z4170,Z551,Z551⟩,⟨(R (R Z1435 u20 20) u60 60),Z4966,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z5679 u38 38) u102 102),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3255,(R Z6877 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7357,Z88⟩,⟨Z926,Z4442,Z926,Z926⟩,⟨(R u93 Z1583 93),Z5143,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3793,(R (R Z7463 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1124,Z4670,Z1124,Z1124⟩,⟨(R Z1840 u44 44),Z5306,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6476 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z472,Z4056,Z7692,Z472⟩,⟨Z1317,(R (R Z4840 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u108 Z2164 108),(R (R Z5552 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3029 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z579,Z4211,Z579,Z579⟩,⟨Z1451,Z4997,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z5738,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R (R Z7038 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R (R Z7406 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4487,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1647,Z5208,Z1647,Z1647⟩,⟨(R u113 Z2551 113),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3852,(R (R Z7486 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1147,Z4738,Z1147,Z1147⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨(R u103 Z2830 103),Z6540,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z502,(R (R Z4087 u38 38) u102 102),Z7735,Z502⟩,⟨Z1359,Z4888,Z1359,Z1359⟩,⟨Z2209,Z5598,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4252,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5042,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,(R (R Z5810 u38 38) u102 102),Z2382,Z2382⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7267,(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4370,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5095,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6020,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3699,(R (R (R Z7429 u16 16) u24 24) u80 80),Z185⟩,⟨(R u84 Z1036 84),Z4536,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1737 u38 38),Z5241,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3885,(R Z7611 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1199,Z4774,Z1199,Z1199⟩,⟨(R u103 Z2027 103),Z5488,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2934 113),Z6608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z535,Z4138,Z7809,Z535⟩,⟨Z1406,Z4932,Z1406,Z1406⟩,⟨(R u108 Z2275 108),Z5656,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6844,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R Z7320 u24 24),(R u1 Z44 1)⟩,⟨Z883,Z4404,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5122,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z264,Z3759,(R (R Z7447 u16 16) u80 80),Z264⟩,⟨(R u93 Z1083 93),(R (R Z4600 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5270,Z1815,Z1815⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6428,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4016 u38 38) u102 102),(R Z7674 u24 24),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),(R (R Z4817 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5527,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3011,(R Z6712 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z557,Z4188,Z557,Z557⟩,⟨(R (R Z1439 u20 20) u60 60),Z4972,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),Z5693,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3261,(R (R Z6932 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,Z7372,(R u1 Z92 1)⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨(R u93 Z1593 93),Z5152,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6260,Z2522,Z2522⟩⟩,⟨⟨Z300,Z3800,(R (R (R Z7467 u16 16) u64 64) u80 80),Z300⟩,⟨Z1133,Z4675,Z1133,Z1133⟩,⟨Z1848,(R (R Z5422 u38 38) u102 102),Z1848,Z1848⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6500,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z477,Z4070,(R Z7704 u64 64),Z477⟩,⟨Z1327,Z4849,Z1327,Z1327⟩,⟨(R u108 Z2173 108),Z5566,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3034 124),Z6771,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4218 u38 38) u102 102),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1455 124),Z5006,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2328 109),(R (R Z5755 u38 38) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R Z7069 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z988,Z4496,Z988,Z988⟩,⟨(R Z1655 u80 80),Z5212,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3857,(R Z7521 u64 64),Z340⟩,⟨Z1167,(R (R Z4742 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u103 Z2004 103),Z5448,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2835 u120 120),Z6556,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z507,Z4099,Z7743,Z507⟩,⟨Z1369,Z4906,Z1369,Z1369⟩,⟨(R u108 Z2217 108),Z5603,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6807,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R u93 Z1487 93),Z5059,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z5856,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3395,(R (R Z7173 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38661 ok38661)
