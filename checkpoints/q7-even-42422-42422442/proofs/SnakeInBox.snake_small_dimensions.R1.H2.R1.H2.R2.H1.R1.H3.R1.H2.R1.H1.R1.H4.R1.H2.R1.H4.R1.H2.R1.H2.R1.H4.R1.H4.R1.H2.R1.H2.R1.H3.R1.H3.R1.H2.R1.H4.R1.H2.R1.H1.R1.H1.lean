import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s28791 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3539279) (lf 548871) (lf 548871)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322848423038629232654) (lf 792723704772952100) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368015970476) (lf 1108004265656238102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 783712101566103580) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 117661971955796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 972867688592605192) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 1044953872617766960) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136348821) (lf 864786796906020910) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 7896026217641687826484) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 936849886958518284) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521802424) (lf 1071986468182671468) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298276018015710412876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9076861011850404134926) (lf 6912794663) (lf 6912794663)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 12080185396) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 114361021718576) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 972885282657959972) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293049483) (lf 12080930868) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 7527055302971760164908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354476007636) (lf 936857583271591944) (lf 136354476007636) (lf 136354476007636)) (node (lf 9298276040563618382004) (lf 1107999869891428408) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1543675913) (lf 105564055650368) (lf 1543675913) (lf 1543675913)) (node (lf 8389107765) (lf 1135006070466002996) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 1098997065730392076) (lf 876647) (lf 876647)) (lf 16510730430)) (node (node (lf 12416589991) (lf 10469621788) (lf 12416589991) (lf 12416589991)) (node (lf 126458200121538) (lf 828747552714588168) (lf 126458200121538) (lf 126458200121538)) (node (lf 13282196222757368004680) (lf 936856484565254164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522863))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 7583703087) (lf 131953610063926) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 14497218715) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856721) (lf 972874287675736102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95667109314694) (lf 14362632278) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 7822338316140471222316) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 9003074032256896827400) (lf 1827027) (lf 1827027)) (node (lf 136905775440087) (lf 1044953873959944260) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10478164980977407000588) (lf 117658683621448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 9150593966940080570422) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 936839991487938574) (lf 1990851) (lf 1990851)) (lf 1729448235124916288)) (node (node (lf 828759099600830600) (lf 7822230220953321111580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980235) (lf 698139315632504846) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 936838892513165334) (lf 16040943819) (lf 16040943819)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 16107044936) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 9002650693891923230728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 1098997067475222566) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 94562832187427) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404404) (lf 7896026214343152943150) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6241755165) (lf 936838891842076684) (lf 6241755165) (lf 6241755165)) (node (lf 8121131113) (lf 9076861042636729712710) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351843) (lf 136347495546947) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 9298113881832055013440) (lf 12953526449) (lf 12953526449)) (node (lf 15638241445) (lf 972885281181564942) (lf 15638241445) (lf 15638241445)) (lf 3490065)) (node (node (lf 26941055082509) (lf 9298077833243826683932) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 698140415546802196) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 936856484699471894) (lf 139104127639757) (lf 139104127639757)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 114360215437339) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 936839992964333604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624254603) (lf 85766739353628) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 972868788104249352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028069) (lf 1108004267401068592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954862087049461892) (lf 98966985834548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 864790089736650804) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 972885281047347212) (lf 193520556818524) (lf 193520556818524)) (node (lf 1007731) (lf 9076870070726705397868) (lf 1007731) (lf 1007731))) (node (node (lf 10847144912192639614982) (lf 1135039055815114819) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276964839618) (lf 1135043453861691470) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257831) (lf 6493992585651732906004) (lf 15638257831) (lf 15638257831)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 105015105872015) (lf 117659824472116) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995510293) (lf 882806692436803640) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584210993) (lf 9002902910864219226148) (lf 7584210993) (lf 7584210993))) (node (node (lf 112710479093893) (lf 12886237248) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 8855247897879028072492) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 118761215557640) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 936857587298123844) (lf 2023543) (lf 2023543))) (node (node (lf 153933104447496) (lf 1008911876090257472) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9076861010750892507148) (lf 1892581) (lf 1892581)) (lf 8389599345)) (node (node (lf 15637880999) (lf 131951865233436) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575395639430) (lf 118757658787848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 118761215655956) (lf 16712016103) (lf 16712016103)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678124) (lf 112163071557696) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134705007206597) (lf 127557845606504) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 7305793449980110340134) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11678113926) (lf 15033172035) (lf 11678113926) (lf 11678113926)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 7231763265011608305676) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 9076861041537218084932) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312397) (lf 954875282128011340) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 1080969471201968192) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 7231916388498450808846) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 1044936280432230536) (lf 9297969746852769595420) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12249124504285601153092) (lf 747682759824424974) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 972868789043773462) (lf 68727060930637) (lf 68727060930637)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 936830095480487944) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306159701) (lf 972878686393401392) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 9297978763947629002798) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 6494001588452941152268) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 134154915807348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 1080980466318344259) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 972886380693209102) (lf 16443547845) (lf 16443547845)) (lf 3408153)) (node (node (lf 59926403915789) (lf 9298275991627431346204) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 882790749048438804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 8707754997987748134934) (lf 132507057823949) (lf 132507057823949)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 116559910174766) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107962577) (lf 828753601303609382) (lf 16107962577) (lf 16107962577)) (node (lf 16175194343) (lf 936845490522554404) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 954848888547205148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509781) (lf 8707655911099364409352) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641205941) (lf 972885284000137272) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659603) (lf 1116991671687995444) (lf 5838659603) (lf 5838659603)) (node (lf 1400987) (lf 9298023803242437673012) (lf 1400987) (lf 1400987)) (node (lf 123709890961617) (lf 8560181039900245147660) (lf 123709890961617) (lf 123709890961617)) (lf 114852565098911132447113276)) (node (node (lf 15503581351) (lf 1135043458626453624) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 85221681618958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 972868788909555732) (lf 16577781959) (lf 16577781959)) (lf 3375405))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 138550545711156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262509879316) (lf 891820488761327684) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584161841) (lf 1071971071530221604) (lf 7584161841) (lf 7584161841))) (node (node (lf 918820095354028164) (lf 589891) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669491) (lf 7527136367765052981292) (lf 135802102669491) (lf 135802102669491)) (node (lf 679963) (lf 1098992667415445512) (lf 679963) (lf 679963)) (node (lf 13798705064518622167094) (lf 9002902928456405270596) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 864791189248278582) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 6789077437138304417806) (lf 1876131) (lf 1876131)) (lf 8389533761)) (node (node (lf 15637815461) (lf 774704902646890524) (lf 15637815461) (lf 15637815461)) (node (lf 57729259970569) (lf 1107970729612066824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 1107999867475509268) (lf 16712081641) (lf 16712081641)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 12953460911) (lf 131954281152576) (lf 12953460911) (lf 12953460911)) (node (lf 8117540287063797563540) (lf 1108015261108060268) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 972886382303821862) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288457225) (lf 16107724912) (lf 3288457225) (lf 3288457225)) (node (lf 3825655861) (lf 1135001672419491884) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 8707502790911056789516) (lf 6510321749) (lf 6510321749)) (node (lf 9150697582724241866934) (lf 1071971073811923014) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15101075613) (lf 1080976068271767619) (lf 15101075613) (lf 15101075613)) (node (lf 1564847) (lf 9150503900445091135552) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8560081961807954444302) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 882790748645785614) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630988) (lf 8560081966206000955414) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 136353133035596) (lf 16308920467) (lf 16308920467)) (node (lf 135804653084887) (lf 936831194992132104) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727597867061) (lf 936857585955946544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3557007381) (lf 1008900880973979692) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184565) (lf 8855301942174068244526) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832803997) (lf 6789194529629104635916) (lf 14832803997) (lf 14832803997)) (node (lf 136905775456473) (lf 1108013065641574504) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773348927598900822020) (lf 1008923970718318659) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 1117024657037197384) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1071971070053826574) (lf 7449944167) (lf 7449944167)) (lf 3391773)) (node (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 747680004065943574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1044949472826425366) (lf 132507057627309) (lf 132507057627309)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 136351119769646) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430150867) (lf 828759098861748272) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 9002803831672416895012) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020136461) (lf 1134996726765027356) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759972) (lf 136355548954736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687700) (lf 8560117987306438590472) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664330421) (lf 1044949475108126776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117657878806662) (lf 1080963977066709046) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575901) (lf 7896125296833490157620) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 1062963870664851468) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139104060407996)) (node (node (lf 11879637157) (lf 100066027552796) (lf 11879637157) (lf 11879637157)) (node (lf 47834057990151) (lf 698136016694919176) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 972874286467776532) (lf 1908841) (lf 1908841)) (lf 3359023))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 12214452278) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771155) (lf 114362497417243) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107185) (lf 1062968270321975332) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828892453707908) (lf 639043) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669463) (lf 9150449846254446313516) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1071975467697684488) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 1062963874422947908) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269907) (lf 1135012667535679552) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 9150449851752004452406) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 6493992582353198022670) (lf 1892515) (lf 1892515)) (lf 8120967233)) (node (node (lf 12416589961) (lf 7084360458003596869660) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 114359612309516) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 9003056024455457079316) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178809))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 16174686381) (lf 639048) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 8707493781512778776584) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 1098992669428711462) (lf 16577896691) (lf 16577896691))) (node (node (lf 149536802717708) (lf 16912449603) (lf 149536802717708) (lf 149536802717708)) (node (lf 8120639543) (lf 9298167914032467279916) (lf 8120639543) (lf 8120639543)) (node (lf 6241820749) (lf 972859992279531532) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393785) (lf 1062968272603676742) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1835200) (lf 1135019269370642508) (lf 1835200) (lf 1835200)) (node (lf 12953575609) (lf 1116998268757852224) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 972878684111699982) (lf 6778560549) (lf 6778560549)) (lf 3375377)) (node (node (lf 15772016811) (lf 7822338307344378200092) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 114358739755022) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623227781164) (lf 9076590800270807924758) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3293509))) (node (node (node (lf 73735) (lf 138551552344099) (lf 73735) (lf 73735)) (node (lf 64325255864357) (lf 15033172046) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 6125057697579801018376) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434528969722038816768052) (lf 1062963873080770608) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 1116987276527599660) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516147) (lf 9150666020136072118318) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 972874285930905612) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 1062977069904658536) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15369347237) (lf 1117015860944044099) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 7896161338824648720460) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1062968268845580302) (lf 7449927751) (lf 7449927751)) (lf 3178789)) (node (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 61029271330887) (lf 882790749182656534) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127393965) (lf 1044953870872936470) (lf 139104127393965) (lf 139104127393965)) (lf 3359055))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 138550008840236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 828752501791981604) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 123159530176596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8781388844198808289288) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 1062968271127281712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 810733704834072708) (lf 1008901980485607470) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548459) (lf 8264961099116549947444) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 972878683977482252) (lf 1843423) (lf 1843423)) (node (lf 1121531562716496056) (lf 1108015265201700972) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 30239724199943) (lf 1117024657037197379) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 1135023662652096590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 936831195797438484) (lf 16040927463) (lf 16040927463)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 112162266251316) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 118759068229680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 936857585150640164) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112710479093899) (lf 12080144436) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 972886380290555912) (lf 778333) (lf 778333)) (node (lf 9150688575524852891828) (lf 1044953873154637880) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825393685) (lf 105558351306816) (lf 3825393685) (lf 3825393685)) (node (lf 4094009373) (lf 9150539922645040398388) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1108004264985149452) (lf 843843) (lf 843843)) (lf 16510599358)) (node (node (lf 11879637129) (lf 116558702215196) (lf 11879637129) (lf 11879637129)) (node (lf 117661100425350) (lf 882790748243132424) (lf 117661100425350) (lf 117661100425350)) (node (lf 13282196226605860044872) (lf 972885281584218132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 136351656640566) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771141) (lf 127557308735592) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856689) (lf 8707655927592038826022) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597698182) (lf 14362001475) (lf 9597698182) (lf 9597698182)) (node (lf 7010591510958326464662) (lf 7896125292435443646508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 9076861008551869251592) (lf 1827019) (lf 1827019)) (node (lf 136905775440055) (lf 1062968272469459012) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478164998020038606868) (lf 131948912115779) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 9150666024534118629430) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 972868788506902542) (lf 1990819) (lf 1990819)) (lf 3187075)) (node (node (lf 1044936280432230564) (lf 7896017197248293535772) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1053954476615417994) (lf 675618011243266062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 972867689532129302) (lf 16040943787) (lf 16040943787)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 16643981384) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 6051198663690790535176) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16309182643) (lf 1108004266729979942) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 94568939323436) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 8264961095818015064110) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 972867688861040652) (lf 8389369885) (lf 8389369885)) (node (lf 8121131065) (lf 127557846040680) (lf 8121131065) (lf 8121131065))) (node (node (lf 1368227) (lf 138546787237955) (lf 1368227) (lf 1368227)) (node (lf 869299194305118384) (lf 8855401031261475225664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 8560172033800502018062) (lf 16443613413) (lf 16443613413)) (lf 3522833)) (node (node (lf 59926672416805) (lf 8855392004271011168284) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 747682760227078164) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 972885281718435862) (lf 139104127639725) (lf 139104127639725)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 11677532206) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034097868) (lf 114360216412196) (lf 15034097868) (lf 15034097868)) (node (lf 110620845065368920025317422) (lf 6789194542823244169252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476787339) (lf 918823944650850332) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 123159664394326) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 9002758780282980319240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104933028053) (lf 9076861030542101807152) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954862087519248516) (lf 98961281540148) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564827) (lf 7822284277342989189172) (lf 1564827) (lf 1564827)) (node (lf 123710025179345) (lf 8707745985290935238668) (lf 123710025179345) (lf 123710025179345)) (node (lf 1007723) (lf 9076897092324469669996) (lf 1007723) (lf 1007723))) (node (node (lf 88859811120685952352403462) (lf 1135039060579942512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954875284410613892) (lf 9150666041026793046100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 936838892378947604) (lf 16577847527) (lf 16577847527)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 123157382692916) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 118759605100600) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 118761215787044) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552835717) (lf 12885450816) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1044949471886901256) (lf 778315) (lf 778315)) (node (lf 66528440148023) (lf 972886384317087812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 153935386165268) (lf 1080969474624847936) (lf 153935386165268) (lf 153935386165268)) (node (lf 12953559213) (lf 9298239976024551850036) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 936830095883141134) (lf 1925349) (lf 1925349)) (lf 8389599329)) (node (node (lf 15637733513) (lf 136349911810076) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 1044920334828765192) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 1044949472692207636) (lf 136905372803301) (lf 136905372803301)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 12885540928) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 129756868862060) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 936856485773213734) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 95667109314694) (lf 15033983072) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 7305550241306580729868) (lf 1663131) (lf 1663131)) (node (lf 16577781975) (lf 118761216065606) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684861581) (lf 954875276826345539) (lf 12684861581) (lf 12684861581)) (node (lf 1581247) (lf 1116998268757803072) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 7305703364793423233038) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1044936280432214152) (lf 7527091322972686172188) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12249052438445024641036) (lf 792711602964226062) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 6789194535126662774806) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 117661435084876) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415315) (lf 972858892499451912) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306159669) (lf 8707691961886615994416) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161436819) (lf 954857689941966892) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 864786791201767470) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 7305658327697637818380) (lf 15101304989) (lf 15101304989)) (node (lf 136905775554793) (lf 135254427435126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 55528894341157) (lf 1117009263874179139) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 9298276011418640646208) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 118761215606798) (lf 16443547813) (lf 16443547813)) (lf 3424537)) (node (node (lf 90673421238059478307651620) (lf 95669054717996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 114359612375060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 9002902903167637831702) (lf 132507057823917) (lf 132507057823917)) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 91277957880799342247591950) (lf 117659421818926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131956429430988) (lf 891803996086911014) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 972874287541518372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043093) (lf 9002803816279254106120) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641074869) (lf 936857586492817464) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3691175943) (lf 1135006073083625524) (lf 3691175943) (lf 3691175943)) (node (lf 855787295240175770) (lf 954862082686779444) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305049) (lf 8707754992490189996044) (lf 15101305049) (lf 15101305049)) (lf 139104597410012)) (node (node (lf 12282290311) (lf 94568469331996) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 96767426125872) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9002758786880050085908) (lf 16577781927) (lf 16577781927)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 105565330604086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308434414017740820) (lf 114362363895876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312605488510992432) (lf 1098992669294493732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918828891447050372) (lf 1597512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 864785691690139692) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007691) (lf 1107999866670202888) (lf 1007691) (lf 1007691)) (node (lf 113038991888536552793096246) (lf 9076689904751377694788) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 237595) (lf 1116998268757762112) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 7822284278442500816950) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 7305586271203111387150) (lf 1925351) (lf 1925351)) (lf 8389402689)) (node (node (lf 12416491657) (lf 7527046286976412385308) (lf 12416491657) (lf 12416491657)) (node (lf 1477220814650114056) (lf 698139315498287116) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1117024664621465828) (lf 1044953870738718740) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 16174686383) (lf 136352327729216) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 1108015258960576620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 118761215803430) (lf 1990771) (lf 1990771))) (node (node (lf 3288440841) (lf 16644333688) (lf 3288440841) (lf 3288440841)) (node (lf 66524279136309) (lf 8855392013067104190508) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 9002650696090946486284) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 1098992671576195142) (lf 2039929) (lf 2039929))) (node (node (lf 1573020) (lf 1080976073842098252) (lf 1573020) (lf 1573020)) (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9002803819577788989454) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 11611234443) (lf 8855301932278463594524) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 891797947900542990) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630956) (lf 8707655918795945803798) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 138552156323916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881943) (lf 972859992011096072) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306044981) (lf 972886382974910512) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5704491029) (lf 1080958479508570156) (lf 5704491029) (lf 5704491029)) (node (lf 16711622837) (lf 9150449847353957941294) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 7231916387398939181068) (lf 16980353229) (lf 16980353229)) (node (lf 136905775456441) (lf 1099008065410072684) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414894044026257412) (lf 1080981565829988419) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1135043453861691464) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1098992667818098702) (lf 7986815079) (lf 7986815079)) (lf 3440925)) (node (node (lf 97318390243469) (lf 11543314476) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 828744798566572054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1062963871335940118) (lf 139104127590605) (lf 139104127590605)) (lf 3391821)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309199059) (lf 828759096714264624) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 9076590807967389319204) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167620109) (lf 1134992876326379548) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454570708) (lf 9002839845076273135624) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 134705544077493) (lf 1062963873617641528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117659959222418) (lf 1116992771199623222) (lf 117659959222418) (lf 117659959222418)) (node (lf 8389140541) (lf 8855355988668131672116) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1098992667683880972) (lf 876645) (lf 876645)) (lf 1139544861982818492)) (node (node (lf 12416508069) (lf 105563585773596) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 698139315229851656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 936849887495389204) (lf 66528037642313) (lf 66528037642313)) (lf 3408175))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 3288719405) (lf 116560447045686) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319301) (lf 114362498113606) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 1108004266595762212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 1597518) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 918828887084433452) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 1098997065461956616) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 1071971073677705284) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 1135014321366990912) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 918834384776822838) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 936838891976294414) (lf 1990891) (lf 1990891)) (lf 7584096321)) (node (node (lf 15637881009) (lf 810733699665920028) (lf 15637881009) (lf 15637881009)) (node (lf 5302231115) (lf 118757658820620) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 9076861015148939018260) (lf 16040960235) (lf 16040960235)) (lf 3277113))) (node (node (node (lf 4764852231) (lf 3277175) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607917) (lf 14227767368) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 6493893499862860808200) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1107999868683468838) (lf 16443662547) (lf 16443662547))) (node (node (lf 149536802717704) (lf 16913031292) (lf 149536802717704) (lf 149536802717704)) (node (lf 4362543157) (lf 9150666019036560490540) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 6125057699778824273932) (lf 8389369941) (lf 8389369941)) (node (lf 8121147497) (lf 1098997069622706246) (lf 8121147497) (lf 8121147497))) (node (node (lf 15033958556) (lf 116553870327875) (lf 15033958556) (lf 15033958556)) (node (lf 12953575601) (lf 1135012667535769664) (lf 12953575601) (lf 12953575601)) (node (lf 15906709733) (lf 9002839848374808018958) (lf 15906709733) (lf 15906709733)) (lf 3408145)) (node (node (lf 8633859947400709554314) (lf 7896125283639350624284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 118757658837006) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 936849887629606934) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))) (node (node (node (lf 73733) (lf 10469531676) (lf 73733) (lf 73733)) (node (lf 64325255864341) (lf 16107044942) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 6493992579054663139336) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187076642734132) (lf 1071971072335527984) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117108525670547) (lf 1116987273641484332) (lf 117108525670547) (lf 117108525670547)) (node (lf 516139) (lf 9298239972726016966702) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 8560081960708442816524) (lf 6510338135) (lf 6510338135)) (node (lf 136904835801273) (lf 1071984269159415912) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15369412773) (lf 1135030262339436640) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 8855392030659290234956) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 1071975468100337678) (lf 7449927719) (lf 7449927719)) (lf 3195173)) (node (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104501263) (lf 114359612391446) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007368016167116) (lf 1062968269382451222) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408207))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 882795697320525860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007367613317292) (lf 9076861016248450646038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 131955623329876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 9002749773083725561864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 1071975470382039088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954848892909928580) (lf 1116988373153112110) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548443) (lf 9150404814656219037748) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 7305793435686459179020) (lf 1827031) (lf 1827031)) (node (lf 1121530463204868280) (lf 1108019663248212084) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628540203047) (lf 1117024662070427760) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1117024657037197390) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 972859992816402452) (lf 16577798375) (lf 16577798375)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 12080234548) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1044931880975925296) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 972886382169604132) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552835723) (lf 12215148598) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 8707754990291166740488) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 1108004267937939512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825393673) (lf 954868679756505152) (lf 3825393673) (lf 3825393673)) (node (lf 8389107757) (lf 9298113875234985246772) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 8707908114877520871436) (lf 942147) (lf 942147)) (lf 15973728446)) (node (node (lf 15637815463) (lf 117658213859356) (lf 15637815463) (lf 15637815463)) (node (lf 126457193447558) (lf 891797947497889800) (lf 126457193447558) (lf 126457193447558)) (node (lf 136905372803303) (lf 936857584076898324) (lf 136905372803303) (lf 136905372803303)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3539307) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 138550679928886) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 129756331991148) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 936849888703348774) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95667109314694) (lf 15033172003) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 9003083039456151584776) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 1098997069488488516) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020038606860) (lf 136347495497795) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 9298276005921082507318) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 8707610878401625505806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139)) (node (node (lf 1044931881714614408) (lf 8855247889082935050268) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679437) (lf 698140415144149006) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 7305658333195195957270) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 16912449608) (lf 7717969971) (lf 7717969971)) (node (lf 12618104422856248573974) (lf 6124985639985762959368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1108019665060905138) (lf 9076861025044543668262) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14161191059) (lf 94562832375852) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8855256906177794457646) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077753) (lf 129756869296236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 9002893891570336563214) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 59926672416781) (lf 9150539909450900865052) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 792718756500865044) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 936857584211116054) (lf 130307900154029) (lf 130307900154029)) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 112161863598126) (lf 61026184060967) (lf 61026184060967)) (node (lf 16107839692) (lf 114360216150052) (lf 16107839692) (lf 16107839692)) (node (lf 16175194347) (lf 7231916400593078714404) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 918820090991370268) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 936845488643506184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028021) (lf 7305793459875714990136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 8265006135112823734324) (lf 1466539) (lf 1466539)) (node (lf 15101321433) (lf 936857583540027404) (lf 15101321433) (lf 15101321433)) (lf 2072701)) (node (node (lf 12282355879) (lf 1135043456478969976) (lf 12282355879) (lf 12282355879)) (node (lf 1026932878448541828) (lf 9298239993616737894484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 972867689397911572) (lf 16040911047) (lf 16040911047)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 131953475846196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879364) (lf 1098979474550980664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695729) (lf 1044949473765949476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104703966975552176150) (lf 7527091331768779194412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 1062963870396416008) (lf 680011) (lf 680011)) (node (lf 65428660084791) (lf 8560181070686570725444) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 153935386165256) (lf 1080969471201927232) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953559197) (lf 864791188845625398) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 9002677718788222386190) (lf 1990885) (lf 1990885)) (lf 8389599297)) (node (node (lf 12416589989) (lf 138548935098396) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 1071941932593037320) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 1062963871201722388) (lf 16175145189) (lf 16175145189)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 1099005862830047336) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 972885282792177702) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1006739465) (lf 16107462768) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 1080958476085739564) (lf 1515577) (lf 1515577)) (node (lf 999920077649821850) (lf 936826797213990924) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 16577781943) (lf 1044949476047650886) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 963882476215304259) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 918839882334961728) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 936845489046159374) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 1400875) (lf 7896026204447548293148) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 792718756098211854) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722466349) (lf 936845489583030294) (lf 62129722466349) (lf 62129722466349)) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 8707529810309797806088) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415253) (lf 936856486444302384) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 963864884029186092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 7822284274044454305838) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 972868788372684812) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554777) (lf 1062977069367787624) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10773348927599370608674) (lf 1135023662652096579) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 1135023662652096584) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1044949472289554446) (lf 15369543845) (lf 15369543845)) (lf 3522841)) (node (node (lf 90673421238059478307651596) (lf 98967589650476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 118757658886164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 9076689879462610255894) (lf 139104396091597) (lf 139104396091597)) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 114360350629926) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 8560081973902582349860) (lf 16175194287) (lf 16175194287))) (node (node (lf 3020005387) (lf 1080949679992627228) (lf 3020005387) (lf 3020005387)) (node (lf 134702322458773) (lf 136354475212896) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 936849886690082824) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664461525) (lf 972886383511781432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 1135014320561684532) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 918833285265195060) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 118761215590412) (lf 15101305041) (lf 15101305041)) (lf 139104597409980)) (node (node (lf 15503646887) (lf 95667980976156) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 698134917183275016) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 6789194534027151147028) (lf 15503777959) (lf 15503777959)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 12214403126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509764628) (lf 118760410406980) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107241) (lf 1107999868549251108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828892453707914) (lf 13690830915) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107859607) (lf 7896071249239915102252) (lf 101717107859607) (lf 101717107859607)) (node (lf 614427) (lf 1044953869933412360) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 118761216049220) (lf 16712130803) (lf 16712130803))) (node (node (lf 221203) (lf 1116999922857476160) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 7896071254737473241142) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 936831195394785294) (lf 1990887) (lf 1990887)) (lf 8121098337)) (node (node (lf 15637880997) (lf 7895981168451274506268) (lf 15637880997) (lf 15637880997)) (node (lf 12101532526851584983048) (lf 792718755963994124) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1925227) (lf 1062968269248233492) (lf 1925227) (lf 1925227)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3473779) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607919) (lf 138551351017536) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 936825697433911304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 1062963872409681958) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225005487863463944) (lf 16643981379) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362543159) (lf 9298113870836938735660) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 936830095748923404) (lf 8389402717) (lf 8389402717)) (node (lf 8121147509) (lf 1107999870830952518) (lf 8121147509) (lf 8121147509))) (node (node (lf 1835164) (lf 1117004865827602499) (lf 1835164) (lf 1835164)) (node (lf 4362543153) (lf 954868679756595264) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 7305739393590442262542) (lf 7852564549) (lf 7852564549)) (lf 3383707)) (node (node (lf 15772000427) (lf 954848888547246108) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 114358738968590) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 8781442895090918227990) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 3244417) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 14227767374) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8559964864919107715080) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305913909) (lf 118761215885360) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704687637) (lf 1080958476085649452) (lf 5704687637) (lf 5704687637)) (node (lf 16711688377) (lf 9298023799943902789678) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 7305703363693911605260) (lf 14832738461) (lf 14832738461)) (node (lf 136905775325369) (lf 1108015264664830060) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12148121765) (lf 1080987063388209219) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 1080976068271784012) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1107999867072856078) (lf 7047274567) (lf 7047274567)) (lf 3473693)) (node (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556295) (lf 828747553654112278) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 1098992668354969622) (lf 139104127590573) (lf 139104127590573)) (lf 3440973)))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 100067638165556) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 882802294390292528) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 936849888569131044) (lf 1974385) (lf 1974385))) (node (node (lf 5167751181) (lf 11677491246) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 138555109113976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006221012) (lf 936856483759947784) (lf 136354006221012) (lf 136354006221012)) (node (lf 9298276040563618513108) (lf 1071971072872398904) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1044953870201847820) (lf 942181) (lf 942181)) (lf 16577847519)) (node (node (lf 11208532105) (lf 10469572636) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 738675560167014408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044900) (lf 972878684514353172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688749) (lf 117659958689846) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 118760544624710) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 9076861023945032040484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5301985295) (lf 14228414548) (lf 5301985295) (lf 5301985295)) (node (lf 105015642742935) (lf 94563235069996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1108004264716713992) (lf 1810635) (lf 1810635)) (node (lf 16712130775) (lf 1098992671441977412) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 112155286896707) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 7896125297933001785398) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 972867688995258382) (lf 1925315) (lf 1925315)) (lf 1729450434685173824)) (node (node (lf 15637815433) (lf 7527082315773431414812) (lf 15637815433) (lf 15637815433)) (node (lf 7181295691) (lf 1044920335097200652) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 9076897043945958047764) (lf 15906726091) (lf 15906726091)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3309943) (lf 2617434119) (lf 2617434119)) (node (lf 16174817457) (lf 14362001480) (lf 16174817457) (lf 16174817457)) (node (lf 65426780905495) (lf 936826796945555464) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 1044953871946678310) (lf 16443662515) (lf 16443662515))) (node (node (lf 149536802701320) (lf 810742501865848876) (lf 149536802701320) (lf 149536802701320)) (node (lf 8120639541) (lf 9298239971626505338924) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 6493992581253686394892) (lf 6241820701) (lf 6241820701)) (node (lf 8121147449) (lf 1108004268877463622) (lf 8121147449) (lf 8121147449))) (node (node (lf 303139) (lf 117653516173379) (lf 303139) (lf 303139)) (node (lf 12953559225) (lf 8855392024062220468288) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 9076626824669780443150) (lf 16443580645) (lf 16443580645)) (lf 3440913)) (node (node (lf 1417261) (lf 8855355975473992138780) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1044920335231418382) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 972878684648570902) (lf 132507057873101) (lf 132507057873101)) (lf 3162439))) (node (node (node (lf 598025) (lf 774708756574732316) (lf 598025) (lf 598025)) (node (lf 64324987297813) (lf 16643981390) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 1098992670099800112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136283283) (lf 1135001675037114412) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558540946620442) (lf 9298276001523035996206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 8707655913298387664908) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933528) (lf 1099005866923688040) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 8855446073854818779212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 1098997065864609806) (lf 7986798663) (lf 7986798663)) (lf 3227941)) (node (node (lf 6936768500368374268044) (lf 123156845821996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197523471) (lf 118757658902550) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 1071975468637208598) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440975))))) (node (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 100067235512366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879339913230) (lf 891802896575283236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 89620667236380) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 136353669906516) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 936839991085285384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 1098997068146311216) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087519248530) (lf 864790095440904244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 9297978767246163886132) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 936856484028383244) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 9076861061328427384936) (lf 1024123) (lf 1024123))) (node (node (lf 10847144907794593103878) (lf 1135039058432458864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1135039055815114830) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 9002686729286012026900) (lf 15638257863) (lf 15638257863)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 116560312827956) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 1071953478740197424) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913457) (lf 8560181053094384680996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 7527082324569524437036) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 9002902895471056437256) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 9076861034940148318264) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3825377289) (lf 1008911880586788928) (lf 3825377289) (lf 3825377289)) (node (lf 8389107741) (lf 9150548929844295155764) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 9003074034455920082956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 135255903944894)) (node (node (lf 12416508041) (lf 123155772080156) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575395639430) (lf 114359612276744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 972886381095862292) (lf 16175145191) (lf 16175145191)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 12885491776) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771093) (lf 130855843618926) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 972878685722312742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11678113930) (lf 15033720928) (lf 11678113930) (lf 11678113930)) (node (lf 9076653869361651925142) (lf 8855355984270085161004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 6051171644292049518604) (lf 1728715) (lf 1728715)) (node (lf 16577880279) (lf 1108004268743245892) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 138546787188803) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 963875879145504832) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 6789194530728616263694) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 1044936279761125512) (lf 9150395794262824747036) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551661581) (lf 738675560569667598) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 936839992024809494) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 13690847308) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 7305577260705321746440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 936849889374437424) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 9150404811357684154414) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 9002749775282748817420) (lf 15101305037) (lf 15101305037)) (node (lf 8121032761) (lf 130856380924014) (lf 8121032761) (lf 8121032761))) (node (node (lf 1466531) (lf 1008922871206674499) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 936857583674245134) (lf 15906676901) (lf 15906676901)) (lf 3375385)) (node (node (lf 33538124849165) (lf 9298113862040845713436) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 828747553519894548) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 972886381230080022) (lf 139104396091621) (lf 139104396091621)) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 11677581358) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429430988) (lf 792724804284579878) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192090799) (lf 7305703376888051138596) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624500363) (lf 954852741669879836) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 136353804124246) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 972874285662470152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 936856486981173304) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691175955) (lf 1080962874132160564) (lf 3691175955) (lf 3691175955)) (node (lf 1466523) (lf 9150449850652492824628) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 972886380558991372) (lf 15101321425) (lf 15101321425)) (lf 8389566573)) (node (node (lf 11745419399) (lf 1135043453861691459) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276495052932) (lf 9298276037806919712880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 936839991890591764) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 1107986673805738040) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584194609) (lf 1062963872275464228) (lf 7584194609) (lf 7584194609))) (node (node (lf 774704907278172292) (lf 1335368) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407757334) (lf 7896026213243641315372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 1071971069651173384) (lf 1007699) (lf 1007699)) (node (lf 13798705064518622167126) (lf 8707755023276515573828) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 153935386148872) (lf 1080971125838446656) (lf 153935386148872) (lf 153935386148872)) (node (lf 16980123837) (lf 7527136373262611120182) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 6493929531958414721038) (lf 1876163) (lf 1876163)) (lf 8389533793)) (node (node (lf 11879620745) (lf 7084324429206577840156) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 1098963530357309448) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 1098992668220751892) (lf 16712016101) (lf 16712016101)) (lf 3506485))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 1108015258624950299) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 936857585284857894) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288457229) (lf 16107044931) (lf 3288457229) (lf 3288457229)) (node (lf 35737953558581) (lf 1116987273641574444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 972855594232954892) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 1062963874557165638) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 1008918473160097859) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 8855355995265201438784) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 972874286065123342) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 3154485291) (lf 7527136358968959959068) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 828747553117241358) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 972874286601994262) (lf 68726792233005) (lf 68726792233005)) (lf 3506497))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 8781316786604770230280) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727597867093) (lf 972885283463266352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 7896071250339426730030) (lf 12953526453) (lf 12953526453)) (node (lf 16980353237) (lf 8707610877302113878028) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554745) (lf 1099005866386817128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10773348923200854310916) (lf 1135023667417153620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1135024762163740744) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1062963870799069198) (lf 1892455) (lf 1892455)) (lf 3375389)) (node (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 738675561106538518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 118761215672342) (lf 139104396091565) (lf 139104396091565)) (lf 3539273)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 131953073193006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 828759092217905179) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 8707655926492527198244) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020005381) (lf 1116978477548462108) (lf 3020005381) (lf 3020005381)) (node (lf 6936804533563976614036) (lf 138553498501216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930389) (lf 972878683709046792) (lf 136904298930389) (lf 136904298930389)) (node (lf 139104664461493) (lf 118761215950904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100065692762246) (lf 1008906378532118582) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575917) (lf 7822338320538517733428) (lf 4362575917) (lf 4362575917)) (node (lf 15101272273) (lf 1044949472155336716) (lf 15101272273) (lf 15101272273)) (lf 139104597278908)) (node (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 639585915689353224) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 936845489448812564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506477))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1071964473856475204) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 1044953871812460580) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7527046286980775231620) (lf 13691805772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 1062968268442927112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538391) (lf 1044949475913433156) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286299) (lf 1135012670153392192) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 8855301946572114755638) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 972859992413749262) (lf 1892547) (lf 1892547)) (lf 8121098305)) (node (node (lf 15637717129) (lf 9150359765465805717532) (lf 15637717129) (lf 15637717129)) (node (lf 1477237857281671176) (lf 882790748511567884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449976939) (lf 1108004265522020372) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 12953460909) (lf 13690830920) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 972854494452875272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 1071971071664439334) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 149534520999944) (lf 16912769148) (lf 149534520999944) (lf 149534520999944)) (node (lf 66524816023607) (lf 8855446056262632734764) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 972858892767887372) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393833) (lf 1044953874094161990) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15033958556) (lf 1135019264605519939) (lf 15033958556) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 1080969471202017344) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 936849887092736014) (lf 7852564517) (lf 7852564517)) (lf 3244303)) (node (node (lf 11745452171) (lf 918820091125661724) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 114359612325902) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630434348) (lf 9002803823975835500566) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3342721) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 14362001486) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 9002686722688942260232) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 1044949474571255856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 1080971124496269356) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 8855392014166615818286) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353181) (lf 936845488911941644) (lf 16980353181) (lf 16980353181)) (node (lf 136905641238745) (lf 1108019662711341172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611185285) (lf 1117015863829921888) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1117004865827618892) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1044953870336065550) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 103915728511117) (lf 11543363628) (lf 103915728511117) (lf 103915728511117)) (node (lf 43435743043599) (lf 828744803063103510) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 1107999867609726998) (lf 130307497500845) (lf 130307497500845)) (lf 3457357)))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 105565196386356) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 891809493645049904) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 936856485638996004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217805837) (lf 13087653934) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354476007638) (lf 972885280778911752) (lf 136354476007638) (lf 136354476007638)) (node (lf 9298276040563618513076) (lf 1098992670636671032) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117659959222406) (lf 918839888039215168) (lf 117659959222406) (lf 117659959222406)) (node (lf 4094074909) (lf 954862082686828596) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 1062968268711362572) (lf 827459) (lf 827459)) (lf 16510730462)) (node (node (lf 15637733541) (lf 112160655638556) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 747682759421771784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 9002839851673342902292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506479))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 4362477615) (lf 123157516910646) (lf 4362477615) (lf 4362477615)) (node (lf 134705007239381) (lf 1071965573368102982) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507191877809) (lf 936845490656772134) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105863866925062) (lf 14227767363) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322647) (lf 1008900880974020652) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810587) (lf 8781713103371979554824) (lf 1810587) (lf 1810587)) (node (lf 16712130743) (lf 1107999870696734788) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478020865789331144716) (lf 116553870278723) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 1116992771199713334) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 6789149494732342476814) (lf 1925283) (lf 1925283)) (lf 1729450434148171840)) (node (node (lf 15637880969) (lf 810733700068573212) (lf 15637880969) (lf 15637880969)) (node (lf 15772262603) (lf 1062926485121359884) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 6493992586751244533782) (lf 15906726059) (lf 15906726059)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3342711) (lf 4765048839) (lf 4765048839)) (node (lf 1080969475564880044) (lf 15033172040) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672326) (lf 972855593964519432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880275) (lf 1071975469710950438) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 8120705081) (lf 9298276000423524368428) (lf 8120705081) (lf 8120705081)) (node (lf 8389369933) (lf 6789140486433576091660) (lf 8389369933) (lf 8389369933)) (node (lf 66528440295481) (lf 9003056051943247773766) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 131948912164931) (lf 319523) (lf 319523)) (node (lf 12953559217) (lf 9150539929242110165056) (lf 12953559217) (lf 12953559217)) (node (lf 15638241477) (lf 936856484162600974) (lf 15638241477) (lf 15638241477)) (lf 3457297)) (node (node (lf 24741897609229) (lf 9150503880653881835548) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1071941932995690510) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 8560117995003019984918) (lf 132507057873069) (lf 132507057873069)) (lf 3211591))) (node (node (node (lf 9195012228) (lf 774704902311346204) (lf 9195012228) (lf 9195012228)) (node (lf 93089501971846011145191444) (lf 16912449614) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164759) (lf 936838891573641224) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 1107999869354557488) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670533) (lf 1135014320024813612) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 7084369478396991160372) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 9002803818478277361676) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 1108013066178445416) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 9298167931624653324364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1108004265119367182) (lf 7986798631) (lf 7986798631)) (lf 3260709)) (node (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879339946054) (lf 747687708499165220) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855504637150434525356) (lf 1098997066401480726) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p28791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d643488350a4d42760908dc0a0030124800509b889a0a4435141ef8082052404381ef015d42660a481049fdf15fc7f750978b7617fa84ac5bb0c35424e31a85830c35424622d908f85460472846c3510e4942161b79084a11706a470e508983b20c4a843c15f0afe0aa40c4508580920e3a841c15f0b020622840c1272016362a83fc425088a0e0c70f507d896e207483dc86d104e142283cc0230056009c6c58e1f088a41de1b7855f071d41d60dd8e10a0e7082c0c350718412032a837c7e12096061a836c149008202e2801ce0902be400c83381b91c22082c3169033030d419e8018e091b8238741529067204d41ae315859ca0d3117432a86b2a02b057c80a50678c5640ce819878ea0cb05240028011088a0412831d05120c31b8471941f783ee07bc189505f8572417623c811aa0b7162c37090251c65416608a839ca0af38cc2158d8aa0ab04946e050538f8a1f8a828c0050022413e223829102114136368858b1f7d412e411878ca093130c1f450478db638d2239c5490b4111b6239846d099941162d08fe91faa20ea821c20d030d123629d869c8917122c260848ca08301cc7b4503f8832122281ec6590ad2151281dc5690886218a419c36f106540e60158381078a048406880d31b1634ec670903782923fe281ac2a9204d40ce3e288430b3940c6014802519c140be2be845d07390b2e2c88067074d0b2616483070595015e02b808300053f2e0ae8fcaa05b1a741358604a04f057c813475790b21d5a815c009000a045a814c0050231409e2bb805d0311409632c86ef0da1408e1b883a0a04301b41d242a18d7a1afc08d429d85420c0414e501f88ea0e8280ec55f0b65406e25c811f869e1c8a08dc11f0022046a4f2c6bf1f511a9e07081028d4319dc33889e48c0b1a9c29686a08c0318142958600a0330bfc392486f90de1e56429879496c319c433a8b60a02f15d42d050158f0a1f740c380bd1fd5404e0e78214a02315b40bf443d887a1332807c6590d3d40361a682c2a017038408c50098dce35da803c0bd0c1235c2802c5651e85400e2ba85771c9d05be0ae802f03d205ba800c0e102113ffe32885bb0c053ff604280c09ff7058c0cbc593032d3ef61a48fbc9ff302140584ff7827604dc0584ff5883619927f9c08501853fc60b281d300413fbe15381889fdb082430d4feb8b023fa61b4839a9fcf0da402f839c9fcb014c02f8ca69fc71dfc42bc84d10ad3f8613383129fbf01240824fdd82c6163c2a247a590b21e927edc59f030e3f66064883a8f47219c3d14f4d83a208b2403c865100d218e1b7803f071d05ce0ae8f4d02e51d363a688629faf0d9c1c04fd590ce1f727e9c15d02dd3f46031807e9f9f08b430d4fcd8c360744189465b8cb613327e5c2770a9e00cc0b84fc98d321c5a05cc0e1020902d605a800701711b3e28286cf0e453f1e1a58fc58d6a1c8a7e1c6950d0615127e0c34b0a061c8c2c5832f09d21c642dd810a9f7f140c7dd4fbd83a209341194fbb86961c927dcc4f30e31042e38b87190cb2158c2a24107820e00240854fb780920e2a7dac0170022030a3a3c0030e8e1d127d9c5c107850ea603883a88ed71ad439184c10cc9120e432876a87530dc4241859107513ec61a887269f5f157c1c44fad8a9e05ba7d5c3711eed3ea61a787209f4f111c24d4fa588ea0e9a224c43b08921332045c08b044a03027d1c32d02a93e86359851d0b413e7e08c801701853e760ac84eb02a53e6e13783129f3313b41f74f9786e2161c1d34f9584ce0b127c9c04902113e4619a833902fd3e3e433883a9e1f04dc26649b79e1e277c04e89b68f7721343dd4f7b86e23dea7c6c35f06253e2e1b78161009600827c4c41909993e1e28a83db08153e162b283e307112f7e5ef84cc9f071dec41e4f818ada012c1c647d990461f627bfc117002e03023bdc8690ef53df632c86d09ef711dc1d14f798b0e3dba7bbc477074d1e0e07183128e971d2c3c14091827602427bac3c309993dce04680c29ee30dc41d14f6f86e20e927b4c3711ed13db61a483629ed7030c00b81169ed316541d24f6782c6065a073c0e7022d3d9607081168ff31fe443988249ec704f40aa4f6189da11427afc37107513d761b8859507513d6e0b18595032d3d6643987f88ecb21343b2484b90b2212a7abc6590d393d5627383ea9ea7216443a4f5190d21f5a40bc825101f21cc40747ff8ec2209a3a7c74f0ffd1e4e43687928f6b205c41787b49e9f09441b14f4d8fb2208c3c04f4b86563ce27a4c7ab10ca1dca7a3c7d710d220f27a2c13b01853c5e2938f17108d3d0e2dd85fc9e8307441174f3f8b0a16ca79ec1d10bee05e40ff4f3b82ca059c1894f3983a2080a79bc78510ce1f5279ac303045d1dc63e4876190da1dc23a8c7510ec13cce0ba833103f93cc614187c90f5321b43d44f2f86e60dd42664f2d882e1182795c2871e453ca61b8858d1e4f01c41d24f258b9607b2791c1d106620c4a790c13309c6050a3aac755101e1182419c569071d1f463bc80c990ce1e12063c0c7001e03223a9c7530fa11e863a987a08e871d0c41985268f3b214c3ce479990e61e6278fc41908a521ae436886a9e3b01840614f1b86020b1278cc33103fd3c5e43388329e2b04cc04c81451e270364788c77110da1d6a787c09901362b22786c3bf07d1) (ReplayFast.packedGroup 6 0x116c1d046d99c5a01ec2c38371203d0f96716807b0b0e0dc41f28e088ca701ec716858706e2194c1d2c0670749194e70e8c7f00f615f403890548afb01ec7bc8e2c87cb01cc1d2407b9c5a01ec63f83e5037e38721f2ce2b20f201ec63f80651c12018c6e082a51c4616041f286d3009a38b437886f71c6a38cc22e86550d66216c426878b03150f96716807b18fe06fc711907900f631fc0328e090b02018469d80631b8201341b48e2d1c3a062c3c787c50fc60f942c185851c6238d41fe845d073d0f962be83e51c2116d61a981528afb01ec63f81bd1c590f9683c807b18fe019470480631b8238741528e230b02018469d804d06d238b4105818b0f1e1f143f1885f07ca38d4164845d073e0ff4718857d0aba38cc32a86d90d6115f600980151c5a16cc36e86b315ce194c307854487cb41e40268e2300f631fc0318dc100ca38240c5878f0f8a21dc71683e50aba156c7198e2f0dc60d54317870f0e790f9683c807b18fe013471180631b820194704818b0f0a219c3dc878f0f8a213c0308d3b04160a942c08013000a004400a8e2d0b6615f432c8e330dc60d54170812304ea033c6c583e5020515f630e85450b6a15f43068e3080f741e4711807b1c5a0eb47158e1f20ea362c0938e1d21c2384409090571b8121264348848a0f341e485a90e1837638b285ace2d037e42d2864c1e50aa20f1c86450b5a16a31fa84ed09d1b1541e683c8e2aa1bf141c86ec35302b141e67118e2d20f243740de8c7ea1bb388c70e807b1c5a0eb470f9075210942be221849ca0eb157c83a5079a0f242bc63f8e1121be437469d504b80be412a86fd079215e31fc03f80070185437606790b119c142ee70f90b3807e01fa857c077038142160938d8aa0f338ac03d8e2d20f2157c70f83ad035631fa83cce2d1c3a01ec0d58c7f075a387c0938d8b20eb111484247bd90e61ef417e50739b822d1e70e837d824a31fa03dce2d00f60df45a3806d1a76019c63f80d120e92d1e0338c7f00e242ba1bec07b1c5a0df40df8b46a0cb42a44318e1e968f38b403d837d217638b403d8c7f06fa2d1c83a905780d2034469d501582be41ca5a3cc7f1b8238ac83c81211b1640547118e090b02057c1be804d000a00440dd90bf1c2238d42c280d319c242cc0a490650206041470f82e505de415c0ad9083030e124408a823f168d436e0568104a02b06a41be43e5829233821bece23009a436c031806506fa38ac7048dc10de242fc71a437d9c560194704858100c234ec0318dc11c3a0da402680050022003c60581231b1606f485f90151c2238d443380cf0faa33841f281491c3e0414058842521520f141be50db9c4631fc7158e1d009a42bc03780691c1234ec2c0907906d2049c6c580cd202a3384433906d0faa435a86cc2a30235435e854907ea1ab15e41fe8fe8a1a714ec30d418b854a420a03dce2d1ef201ec63f8e2d037e388c70e90d11b8206ac0de8e091c22062c03f50c185463d920c5c58100be057c0038009007233840678d3b0182045c86082090546062c3f050d180fe00ec0918d8aa13f1acc84f878e88b3111c250445588aa12ec22c50cf807601fa85bc36f071d412e8418fef054642dc71a418ba096062a866c52b0c351e8e3d18784a1970c0c11650b1807201fa03dce2d1ef201ea845c2a5031140e61f383908c170dbc81c407b9c4638ac03d8e1d211641d22bec3fd0c1501ee03d8125024e37046c580e1215241b467080cd216234ec704857d023211e471a50a9888a111c8548e1ea167151c60583e51c3e155471986592166362c090905f1b8142ce14884470d45086e10d831280f701ec8598e1d21771bec71550b3a16643327f7c15f1fdd42ce03d836900aa432c71a90bb1c120a9c8418e2b20f215f48598d3b20a70334670457d80a60a9c85f90831b821e3c829857ca19b3de471150cb8de238aa864c5b70ba9428e0a480b080f701ec71190c919c2034c85150c38afe057c0c390c30311432603d8e231fe634ec06890a39c22428c8628e2aa147370409290a2a18f05240a950c58b0e3eaa220c51308821282858c0d3034a38427d2c5370a7200822bec57d00aa430203dc07b1f4a38d402a90bb1c1242fc6e0815f0afa42c467080cd1a7643043f088230f1a420c0c390c3854608247bf50c186d20e7422d8f9ea17f0da4154902f210642f682587e0a1633e9471a908b1c2215f402a8ff31a76405443387d51c560da485890a2a177069485ace11211703440698d3b1fe633827d2cfa5037638740928127216a38aa7d2cfa51c2140e602283e707193e967d29039211638ac0928dc120bb0b0482e50b988f613327d2ce231f4a38aa85bc479023942d66e08d8b08f2402a859c78710d21f5c858c125024e37046c580e10082052483f8104a073382403b8237038238ac0698ce101a234ec042858100a6057c2c28c0b20f20f9470f903920ae41c40c3505781a633841b487870f1e21a43e287d70fc60e041c1839d078a116c81b902520ad40e61b4805305460ae48418dc10f0e21a43eb9039024201046c543e586de157c022838d071e0f941eb8437099a11c4286849e9f4b0dc42c28fa4a15f415470e50378082034481b8d3aa15b052402080b0a1570cbc38a50a98aaa38ca853c6b50a89429632e8312a14706ec70e50a18c6a425284fc7c510bd)) (q (ReplayFast.packedGroup 6 0xe6e045807b0a961534719903b1c3d0e0e03d8e230aea0da480b883b10ce1f741ce845b093d0e060458fdb1c3a38ac03d8e230aea0da40458599181a302437f83550c6240ec2d18e1f107a20ec41f854d006a21a443388590fae1f7443a838307020e741cd8429084e0eec27f84b7103a41ec3a0504387563dfe7bf8e1ea0731f143c7503782be0da43c287dd031242441ce503180763f42817c03b204b019403f501f8442022c03d85750b4220ec433878506fa370403180e120953f6e0d18e108443022c03d85470a9a419210dc22104353e7e0dc8e109eff40ec8304f77807e3dd6030807e818b001c06240e780f615d442180e698ff057c10686271fb5302e7ec859e968f0e743f088231082213e318859e9027162c2dd85448fc70dbc30b903c8ee33f446e04595806a0da441e883b10d2219c3eb87dd07020e0c1ce839b0852109c27f83bb096e204c23043a79fb216821d0c0631f3d039e073859e811731fc03d808107620ebc70f8e231c560dbc045804d00a601447048dc10b2a3dda045cc7f00f602041d88e1f06de38ac1d78e23011638443b883a7088a01241c785290ad238cc1d0845b08ea11dc71a8dc10ae6213c36b86550d66216c426878b204e40ba1d3c77118fe01ec04083b11c3e0dbc71583af1c46022c7088b4708ee01c40d083a71c1215bc2c8858d1c6a38c4605878f0f8a210c3f18e330a961b5c793c6250b39302e1b78071074e057c2b79054968f427463f48778b22407a402cf7f1c611dc663f807b01020ec470f836f1c560ebc7118771088a01241c78529168e370423b88768ee338748428c7e8afb21b4402444b8ee20d5a15bc593056e4092040c0811c5510f607284cc8297112c21e40818116384463f807b0296020422d847508ee38d46e08051024a38742be884f1e4e40ba427c2a9205d15f603d8081029611d482340818116384463f857d0102014c81740818afa052c03d80811b8201c4605884f1c6a15cc7cf8d3b1eea1be4719854b0b4220ec4338785206216542c68e091c6240d60af8211030d40c60388f5e9eeb01c41b883a7093e1634286871e981701ec823884f8102370482f857c821f0d9c1c140818afa01ec8188e090aee020471a90350f1e1f14421810f0b42152c2a68e331c3e1f8e37c90ae821f1f8c040d0311c1231fc2be814b0dea04846c590370102213c70f40818242362c2c8807b0aee057c1b88c0b06ce153401585a1107a20ec43488670fae1d143c2838120fe409c1e2849b0546043c289850d0da2000c29d865f01023dd281bc59106e201ec83183a6a06340e42be485d8c4a167a2bece1d20e6052c038908118fd11ce0af818886fb057c2bb908a8297022c7088c7f00f6388c1b4857500aa0df42be845b073a1f84411878d1082217481890170a3a152c2a68e331c3e1be4221847320a634ec1b0814b1b1604846e0847900d2068471a90c31c11052e148814b05ee38d415186b2a06301ec2be903108f2411a818cdc10da631fc711805506fa01ec2ba83690afa116c1ce87e110461e340458e11207238240af8189054604846c5836105ee0a44830457d9c4631fc02a857d1c6a40c46e090372086382482d811a88e70114239505b80f615d415190830f1e1f14421885f202e14743585057866a0c4a82ad0d90311410e711837d2073022c0d08e10a06f15f43f1c7e31c6940c62be8e351c460df463f80550116384485f902f834238222bece230afa417c1be4fa182be4354108906e8afb388c1be8dc10dea31fc090857d1b153dfe82d807a86fb387463f805500f615d41b48599038e3dfc22d839d0fc2208c420885d06fa370423c806f1c6a1b7c09390171b16147486086b29eff01ec2cc81c71c3a31fc839806f2101065e03781630582065a239c36f00f615d480b84730a8e40e47174f278aee057c0c4878f0f8a210c42f8fa09c5b0524081408b811638aa573c15f208521de03883a6909f111424e48139026219440f47e38db601ea3dcc57720291b66373807a874b15342b886270b3d08a683d8804829719642b4909a81cf18c403d408b98fe01ec11b8599038a072c07386d30dea1be471a8e330c6215cc2a5859d1076219c3ee808b2082388a045c07b06d20ebc02a902f01163702073c23700f616640e583a51b82071463f808b856a01bc60580d101a634ec6708f7f01ce022c114831302960d740a94653a0be38d21d2c23700f616640e2904118fe04846c58051021a08dc03d8599074a07121f2c70f171d0e9603d8e23075e15d41b484410afa116c1ce87e1104621041f28653004600ac8188e1f06de11147db838f07ce151c1d28e2e8ca701ec711857506d20ebc22d839d0fbe21a43eb81631816435c25080d101a6140469d8ce11e5e123c03580850082108401043e58afa1104605847108d6133403d857506d20ebc2be845b073a1f84411884101a6338481b83d907c915f603d83af06d2127421284452152111c70f8e330dc200ac1c18f47202d0f967178549074b18b42cf407b9c5a01ec2c3837107ca0e9463f43e59c5a01ec2c383710ca615f41f282a90db238d2240c48121711cf603890c48afb15f471546539e4e37022bec3e502be014c36c8e350afe06243c787c510be38b403d85870ca60dc42be80711b8204846c590511c66195436a873d0d651b6636c8e2a8e7b) (ReplayFast.packedGroup 6 0x3f41d58ef51d92362c2228f0b071609e41ef8171005e34a207ec2a501f93ece3bd81709eef01840de81b91e0e3a9c7bb8ec91f660eac7818ee1219e36ec3c781231c093ece7bb8ec9035e38f40de8f071f5e34a4017854f03723a9c0d18f751f6600ec77a861d1b763f2c3c087d91fae3fae1e2840c9fb73c2c22381089f831dec41e86e70b413ece73285771d4e21cc41e877b1f963ecc6dd4fb7802e04227d9c03b1ee93ebe03090b09f5b068c7324fab8c4a3c22209c3df08251ece1118ffc87e71ecc15543ed87da12f41f94fa181923e7c42c8017211d3e7e2c0805f1f23032483881869f1f08ac2c78f669f0b19f42a241f183e216fc7ad4f8183b215127bfc44d07213dee2ba854d20893dae2e18f5b810e076a79ec34f06253c9e09e8f258a0e055278dc4e90e253c56031900a9c6b01741be4e33866e053a718c4e508a138be0a481069c57139c1f440fd8dce0622076c0fd01d9389e1a3836306020b0a711ca5d022a28d270fc473217a0e7270ec03f0abe0e32708c211141d38262bb85811c4d1b6601f86d89b83130428c402d81be00b404187469b1711344194d3b80ce3dc2670c0671f2d0f06281851881230f040484c7f80c63f440048118981b21cc2a68035107a3d440874c098aea3fa23dcc0590f712d1e2bb818690e715342cf486d8b1a3d7a432cf1b06c5216e2b2838c8fc7162c3f1485586463c522d1c0410b45214e2bb8c7e909b15e47d0484580d23daa41cc3251e49022e1b7808a906f188c864482f86de40f20c5c05f031520b60ae8fac90473f047df41438266050a388c7070e2105b60ae816c82e305740b84145826605120a3c133028d04fe099813e828304cc0a0437f86ce0dfa1c2c36707090e761b4839c830f057c0c347d384963cf21cfc369073d1ede3e987b68eef1f4c3bb476d8fa61db23b1c7d30ec52086417882c901720bc40547ed905e1fb2001c82300051f8641187e08fef214c3fb47eb90a61faa3afc8530ebd1fa643287e88f5721943d547c190da1f023a4c86d0e911fce43687f28f8721cc3e147b190e61ec240fc84d10b5195e42a86568b7321142dc45279072149a40ec8370a4d12de40f84b69037208425b47c3903612da3e0c81d096d0bf63e082fc8f7f1f0c17e47498f7e0bf2001c749000521d629d85fc90d31634811486780b6435242cc05f21050b2e1b882ca90870dc4810483f82c240420b7c55302dd201602f8fea8fbb140c80c47d786e63eca3e2c36f1f6d1e3e0388f7a8f0b05847c8477186de3e123a2c36f1f5d1d060388faa81db04e407641db82ca076a1e1c3730785053e09b814e82ff05840bf438b86de0e2a1c8c36f072109ce0b3827288470dd4211438d86de0e321c4c36f07111b3e1a786ce8dbf01cc7ad43a386de3e02045c3df071901ee18683090589015e1d18e2300ae017c704805b1a76022c03d80631ed6194e0c680c6874f106424243a386e2022c03d8063074611dc715420780c642ca0c4c57702be0e9c0c4407b8116370403d80650ca6434470e420184020c0c10346538116069c03dcdc11c12194c03d8e2a873700ec36c438f8b223dba03dc08b00ba015c03d857701ce38d4154838f1c22409c3c787c510861b6c045839b00f6167431383a11c61194e3298e2a8db3019c03f46539b82382470e808b00ba015c0338653044238c2329c2a500f6022c02e805701ce38d436f85770736409c3c787c510863c9a305c0671edd168e0a48103084f005c05743a180ce08862c68f6e81cf0dc423a82ca80af022c03d8e2300ae039c11083ab1c56387c81d8e330dca1b5c3298e1c844338ac1d08e1d084e015c03d8221208d0ae62dd85fa84430e6c1d08e1d01ce015c03d8e230aea022c0d384790572382463f880481cf015c03d8e23011638ac8218dc10442362c0918e1d01ce109e708838f8372022a073cdc10442362c715839b0246387404580e7034e3822110c22100ae1b64708838f0115088604580571c4601ec11083ab1efe38aa110cdc1084e382407382211c55039e711807b0aea0da407387c50f1e420c08a8b46884f0e842138e1c87431b6402bc0571c550e3e0dc8e1c857f0afc08b43838aea40dc7c7901680af022c1c181b91c220e3c02b8d8a8703159430540578742022c03d8e230756387c01f8fd11b82037c1c0807b0116388c1d083ab1c3e00fc1cd818102be15d41b4807f00c234ec1059003030e38bc3c385650c1621a46708745005a015a1c7c38100f638440458e2307420eac70f803f06de0e6c0af85750b3211141c785290a561594717862d0b3a20ec4338785030e08241068e310ca2186a1d0c08b07063e7c04585a31b820e6c1c0815f00f6388c2ba8369202e20ec43387850fba061c1ce820b08b60e8469d45a387360e0403d8e230853057c2ba8369202e20ec43387850fba41640c4438387020604711808b00f638741c183ab1c3e00fc2148d8b02461dc2214c08b007e0dbc1cd807b088a0e3c2b28e2f2062419a1c1c07b070238741cd8e230116407c80b8d8b1076048c4338dc10f0a018c825800900fd0e0603d8e23011638240328381075642ea1c0ce0907020e0a213c1a701150e0e6c5808b00ca433c0454381811638240d38e1d02463704715905d1c3a022c1c08fdb1c560e6c03d8e23202e0e0c41f850710b221d41aa86310e81))) (q (q (ReplayFast.packedGroup 6 0x1d061bf8f0701fa330c1d78ee10f1e3c0a237c37f1e0e03f46618ef5075e3b8478183b11d9231440908dbb088a145c3e28499079e0f6c1c1c46f08d21332144c0fd198631440668d8100da145c7b88f87081611bc234827b879e13320f9c37f1e0e03f466181f3075e0ec477a8ee11e063b2402283df01160e2c29484450e8209ea0f9c3831dc203f466181f31d1603443f041f39dea0dfc78381f31c7a153c80183831dc23c242b885a31c0a0a240458ec9108236ec781851708ee1264212862518192106020814920da1a9c21282752032043a2d1c0fd198604840928dbb1e063a9c0a4851706c2056a144c5290e823c0a0f9c0fd198607cc6dd82891b02049c06882939d4e06b474542898706165477041f387063b843f0828903e63a2a144c0fd01a2330a0f9cc5103e605240f785a305260a24189835b02a51f866c0859580da3fca1c1c0fd19860154784837f1e0e15c46278c53070601140208ec91b7615343f0859f024216523f0c37f1f563c1a1c1c0fd19860154784837f1e0e15c41c18d81109a219c73287df0fc21dec420900301a23a2c0cc8e3d0a9e05c42d082dd03423a9a801d0031de9410e2a69046a05f11143e2500381fa330c014802b1c7a3b242b6808a8707021407e8cc3070600ac0138ec91b76428c1ef8ef487070e0c7648ef51e06145c1ef840a87073c241bf8f070ae215341c18f51107a21721c1c08506fe3c1c2a68fd7078a428c6dd837f1e0e153407e8cc300aa3c242b88c4f18a604842ca885c86ff03f466190031d163bd40698d2920963b2401590431fb63b841c18f090af201548298e65041a061c3c3878d1ea21f841ce845b205e0f141bf84251e06145c24c502fa05e102a829c08500d6030a825c55f0115362e0248d8a811701140455047821e3f5c822c4d9082e0f343fb881a95cf15ec5735043a08636027c8c2791f21410e07e8cc3200640f60688e8aa04b01c47bc50039dea3c0c323839e9ffb15647eb4fdb8b0e210a7d6c1271d4d3e462ab8170909f082406347a5877e17121c1c0fd19860e0c1d680451d910e7e28b841084f709ec702428d81fa330c09281211d4e0a346dd438381fa330c1d68fac84f704846dd40fd870603f47708067216103f613d8ea701fa15d41cf40fd84f63a9c07e839f837e3c1a07ec38300723c0c13d8ea701fa3a2c1cf800f00ca01847328d810f721e1c3bd8ef5036638f43d283ab1d920f7c1c580b3088a07746dd803310591e9607e8e8b204a0e7c0328e6500c236043dc80c91076213a1cfd0b1070709ec75381a71cca03f474583831c0a01740df8f070aee06cc71e8d29005e07844168779019240546c08061030e0824062c0c500fd0e0e694827b1d4e03f474581b3037e069c71e8f071cca153c2bb900b0ef203243dc8d811e063e443c78ee084f73bd47ed838301fa3a2c7fe8e65205e410c822861d06aa09ec6c080611ef23b8402f81870f121e941248faf1a520784801427b81fa3a2c81e8f091ffa39948178f03070609ec3698059202a1e3406787e11a5242c424f806708b63b841fe839ea08b40bc208503da05e40f47ed504381fa3a2c1068f09207b18ec208502f8a2e3c0a813c517093d3ff60d58fda9e8f3f5c7a3859e9fb709ec3738f069ed30194858438387063c1c2b885751e120e8477043839fb606ac732427b9ed239941c18f0704f63f6e2c08ffc84f73f6c13d500b805e07847e94fdb9e063f6c71e85570ab2402a7edc383036e3c1a13dc3831e0e3da47328fdb1c0a3f043c3877b04f6400e0db8e3c84f70e0c7838f0320063b2481d90751e1636ec13d9026a00703f47458f03006e40dc0b88fd31b7609d413c81e11e1634a42238e2e9fb70e0c78380fd1d163da47328f030e7a3b8402f90031b0240543c3877b205e3b240db8e3d206e00dc6dd81710076038413a82791fb540de01a827702e140be1c18f071e0640ec83a8f0b1b7606dc13d8e3d204f00cc0b8500387063c1c781873d1dc23da47328f9180be018c07e8e8b00fe001c011803d007238f469481e11fa63e443bc4fc180ba0a94239438381fa3a2c7b48e651e0615dc1c18ee100ce3f04812859d10760324801805d1c0a11dc69d50259e0615342a5900b9d9240ec78550038aee061c106900287073da4732857701fa3a2c781805f07063b2481d8f0b0a96402c064883b0c6216721c1cf691cca017c2bb8c4f18a615341d5901703120a94702859500c60e0c0708dba896f201c25b4f69833a38f47b48277205e36ea7b4c1ab1e0e409401f803d1d9238f42a68065204e3da47705027806e0eac0b88f83202d408625c8488a03f1dec41e859ea0331f6c3a58170a023017c2c08ae69f83189c8014fad9dea3b242af808a818308ac0604f77807a01fa1bec309040503f67d681b91d4e0df407e8dbb037a06bc7838e3d0aee3f2c2a78fc086fb3ddc6c0805901fa36ec78181b91d4e40447648035035e38f42ac827702e21de406481bd1e0e15dc1be83ab030e381477082110e8216347845011a02206bc71e501181fa36ec78181b91d4e40ec785827b1eee360402c80330aae05c43bc80c9201606f4783500ba1660df40318e04a00708847844ffd9dc20e6e0338f7881fb03f41cd8ee081fb3ddc6c0805b1e0600ec0d18e65219e06e403181bd035e3a9c7028f071c7a062c2a787870ef6) (ReplayFast.packedGroup 6 0xeac5d1510d974e0ec4619510b90ee1c9a884c221186142162b29084a20f110c1c450fb97d2048487d8bf8978f3d145e3510580be214a881c4c506161c8a880c5ff21ff0f745d3508587ba421287ec5bb1fb943ee09c8477023143e62a6854f183a012c60050f798421d0461150f58aca43ce1ee838ca1e3439c38b50ef8d161c5a7d2c13902763e92875c3b1075a43ac61250ed824e3062875cf79183d312e3a08c4aa1d318ec2064741826e1d02873c55d0dee16ca609c0d3177103065e980c118254396872804b007e2e72872cba3007a301215ac2b52055438e0298ae6a1c3131486cc30b0e49435e09d80caa1ab3d1411648e78136239a869d01f10593f2627783351f91434604f8144a19317742f48544a18b134c04f814518a642d2861c5650ac6113a860c33b09ee41ec38c867d215142fe2e084cca17b05940b1822ca1770a5483850b986de0dcc1f450b589a60f32854c5e70bb61512851c6850d2e151284ec5350a521a8a84dc4d7211d20c63b18830a12315a46c590b70152053a840c2532101423e19180990289422e75b8cab075a3b32842c637212d420e278868b20f542060c68230a0ff16f41e1507b86761c5a83cc417086141ce14984cca08f13dc8235065862e08e483250718ad605fa837c5b10e0541b61a890678d7a08d62828722846308d41848230a0cb073c0f650638c2a4232830c56102fd417e281908ca0bb13a438c505b865e1c6282cc3a91eba0b1282bc5051f75330e10a8cc3080921762b1885d0bfd4156072865f08450a36330828c90171afc39147bd84c60b4c14047af8f3208523d3c56b0ace1c6a258c2830f4e1ebc3de880b096210c211ec1cf047a07b2828c5cf09be1c42823c33b0e310f361dd83cca07b1a3438b50198ac6425a40ec0031039400e36486cd0bbf17ac2ef85449f5b16ec2b185fa9d930ce47644fab82ea0a5a7d0c26705353e3e26183ee9f1b159485b4f8786723d1e27487169e170eec1e44ec989d23b22784c56907193c1e3bb880c9e0705d414c4ef58832121a770c3bb08093b262f787189d4f01c47b24e8b8b22408a732c0f1028538f618681fe9c5b0c240ff4e1fa09a162c8694e05869208ca21cc4390999371608a82aa9b77098c3de4d2998a60f2a0a3cc53028d330e3d0880098a71fdc3ba4c4f8b22182a433c3c309991ece3b087688ca707f4214c1d50bf507ce0c6822c80a3014402980551b8903f60f980fd1e063bd431d839e83bf16040c341a18d461a74133905681fb068477081df1c7a03f47458653035a3a9a07ec0fd1986387c0698d28851b038c13941a181fa330c78383af03be068471e41ef83de0c4a0f3c06b1f1d06860d080fd1986079c74580d31a52010c629801100d2381414681211c5a36ea0f3c1a101fa330c0d681991d4e399409281271c0a36ec034886683bf3c1c0d080fd02d2153c6278ee103be01ac0e381a100d238140358e6501fa330c1d78055085204846dd8f0320a21b8478541df81fa330c7838c4f1dc20ebc2ba805503421ecc69480d303ce39940ef877901923f5442c839d08b604547d08e0483cf06840f381f28f6703f40b481a10f6607ca627c169034207cc07e806d189e34a43d9c0850f6603040e24e1f834201b4629cff30341313e07e8cc301a607cc0d08e8b168f088c0634653834201b40f9858d1ebe03f466181251e0611dc70241e78ca63e3a0efcf0701fa330c014882d03be079c0ee854f02e207cc0d08e8b044605a405d8607189e314c0c08577038e2d1c064883b0b3e18741b0825e968f15dc0298b4708e6098c1a28d81842a1e743df4c518a061c8a439c06d0441219e070858101fa330c02981191eca116c1518e1e90371d3c40d485d8a761a8a0d0c1a11e051d1e05e8a388343360407e8cc3019a34a40d081491dea1d0628b8154882714d486941a19b7603f46618fad1b763c0c42e8f070e8e3a2c07e8cc3004e06847328d81009e07cc0668d291dea0d8428b863f02b6104c764840f0a9a0ec41e280ad1fae097c3ea820901922d1a2b6c56d0e811ed63da84608e8f03f43a38cc290bb03f46618d81037640f2420c3130fc3197413941a181fa330c0d08e8b0e8f03446c045a39022117a237c04507150dfe2b6804b07210a4e04487d683ef076c18941ef8b86076a0d0cd8103e6087c2c780fd198631440668d291dea18fc2d18e0500de06847b38ea7057a0aec09381f71b76097c0f78f8c851314ec29586a283e721041448e0503e634a407e8cc3019a360403487e101fa330c0f98d2908de03346c0883b1e120dfc78387471c7a21741498e8a90bb153c2b88627203e402a420cf0908de0dfc78387471c7a153c2b8885c8e8f0a2470280fd19861d1c02687e180a601547328ee11e0611dc7ae474781fa330c0f98d2906fe3c1c78480cd01a636047458625052620ec3a38f0285270a247028f0906fe3c1c2b880c9108a031c151821d08e63992144c0fd198607cc69482891c7a049406982928e8f11bc784837f1e0e15c42cf88730a8e152c7648f0b08861d0602590b6851303f4661846f03e634a4784837f1e0e15c42a78ef505123b8442e836902ba0144012883d10761dec7ea882d073a044404a874685133c0c1bf8f070a9e11bc07e8cc303e634a40128f090ae20a2476485170822102c30e83c51e8d11be3a0846f1c09)) (q (ReplayFast.packedGroup 6 0x447c02780390fb22e9a027cc45223e009c2ad8023228e3e9487885fb07c2013a013cc450c82008c013804fa23e42c45d34027988a00146098025826e04ec05785f10161008e62282b5004a008c013911121ea3102013cc45004a008c3a08b910702304a011cc130b2a31141b882b52272008c188830b045a009c1b8830b098a013c8858c40809f311415a9148804b0ad4012885318250096012804f18750206188830b1f9d013e60980811fe60fd40274081809e01b41fa40278b0e4282012c023010200940138131222a2ecc83a8bba8263311415a8081005200ac2b88131180915c662282b5018304dc09d80c081030ad46228c1322920204609804f0ae2414c1fa457186220c2c11780c707e90206609804f188a008c2ad85bb0c6a15c42fd85fd07c207ec0408c4507c2160c31a85bb0c360824426822b07e9213662283e1078a015460a915d03be3cdc7fe408180ee02022b8cc4518260ad409b813b016217e405743a5802600542ad85bb0c6a160c2a285b3098a0c2c7e2404f9842311402783e11825013e02782b5800a447c02283a5183a43ac002911f00820e945f28023056a06a487642b5874a15c460f802300ee311415a8c208ae3001488f8041074a2f9462280230ab601540938c19035215c46078c2721ae21345e643a580462e4c5e081a9178a049c002911f00820e925e2c0d1179d2f060028ff3223d2e4e5c98005223e3114011855b0ae2001486b80d117912e4e002911f188a008c2ad87d9172615c62dd86350b0615c42dd800b001a455a5c9c181000a435c1fa47d9800a1f6488f4b9198660eb461d47d98c820f8420645718bf602ac2fe44c98ab240da15ac587000a447c021855b0272131426486411f2e16cc0e086f305da1bec08b8488804701dc6228c1300460e0415a83af076244348978c3110a6001402090fa87f3058402180208047008c15acc13184a0ad400280d11fe62f7215acc452292310a098c3e71fed008e0118c13056a0fe40988b9107f20dc41c99139008a4422098cc1300460ad41b88571227201140208043183a30dc31381308ae3304c15a83f9188a04e409d8b931f1615c402b8c47184230542a787d897273d1460e80d117a115c62b2808a87f331148ae80051fed0ad60118c13188a0ad4002806d22920fe215ac57100460ad45c8cb9317223d141fa4b91988a0c441858b9097273114188830b18422e4686a9150856b15c42a68c1300ee0ad4610885300860712429d14918890ad67a280d117920ad43ecc05310a515c60118371182644e4021857100e601dc188813706163d1411986df03960ba40a9457180e608821fccc2107eb03445eb43a597ca03445e042b58996131425f84c9223504c66028be90a9e30dc2b8859f107a1dec7e5812118520ad45fc404f9fee304a011cc13074a04c402780230056457c622404f80ee311409b813b009e02c48a480af07f207740fd87db07ea02021fcc3c50fb103060fd80ae809f3114002804101820fe41e2804f1ea21f668aa915c8183010c020800503ba013c3bd882d01a22f1a027c04f02721f7c06880c10aea0e7422d8f4502322f040908bc481833d145e9404f82760154029804f01810fe609b80b48263307c02a8c45026e04ec8ad8c4502620fe21fac74b105904c62ba8b93012604c409b8045008643e460e8c0107ea02d40ee882d0ef21e047ea87d91fd20e747eb83bb09fe410a1facc4507c230821d2cc13188a0e9460f8c2700aa0fe401183f487f3452461043f58aea2e4c0498c45026204dc0228043183a300461083e1016a077441687790f023f543ec8fe9073a0fe41fa9042874b311426584c5097e13240688c07074a2f7c623915922910e962ba8c45026e189c1d2915d1fee02d4011804500860774602854f21a50e962ba8055012604c401583a50a9a20f441d8f511faa3f5c7f4839d078a0fe41fa8ff7208600147f98b90980f311409b8c3f18760f848a4913f016a008c0218c3103ba301c1d28f831059457e7fb915d87c20f9c619515b804600ac0148c1d18020f9c0fd80b6a2b300147a25157860a12fc0859102a2a70f748a951558a9a3f5a8a9c10b0bf545462dd858d0c6e186a8a7c3dd074544ce8998b98a29b18e48a5c58f043e42528a4c3e11fed451e09c813b0a7a14fc01051458b16186a8a1c569220d45063e88fd2989700dc7fe87db0e963f4a622cc4b188944fe02283df1fed44f61888305026e04ec05880b5008607fa89dc4430d4544e609c813b02c601cc010513783fe132c09b84bf027602d4057804507d144ce10e9132a26b15242cf51338276032e03580caa26330846238ae7182944be1d88c34a25b1e543e6512b826e054a894c6f90e2d449609b8154a1ef443c87a8ba6982744a487b912b172a4494609512ba25243dc09b80d3174e055428b8ba8a25343dc88f806122561d04894512b97ae033c5dc5129a1ee447c0308bbb019e2f6a893ca13017a29da88fd12721ee033c88f87411e8a2f6a893d11f224b1d045dd5123986a31241d58c3ca1e7159401f90f2a24316ec84950d786220c2c86b511f977243dc0678f4517ad44762ad85bb0c6a160c87885fca2373d145ef51198cfa199288bc67d0e2d435e11790d6a22b00940158bb6a2270c141858362a22330f41d68c34a1e30c1425f90f0a177011c85d510f974a) (ReplayFast.packedGroup 6 0x5627f6c2670d7e0b127f4c063023905f60be87409fc733e464780cd1a9d187e7428e810c3e3a0a7ebc1cb038601947fd4fcf832a0b127e5c0a703f92f962788be48cf33f8c33c4fc584d20a622ecc30d053d175e19a8f5c8a37176428d85d69f4b17743d24f978d7e406c38b4f8b8d1a20fa5bfc5cd16fd05ee348817a9f0717c41004c3b942a30ec5494f81a25a41927bfc5ef208d3dee797810a9ebb17b47dc4f458632165279bc3c71d1d3cd625c8f8e9e570c1c14b4f0383aa0c4a41cca93107227f260cc5cb039e07aa3cbc0ad18311d4606c87510f2d399671e8395095a119a71ec3950801312e2d8825902ea070a623c7950ee905ee0bd829c829b053405690728f5f073c3d786c29883171c1f44bd389be173c5e94c3f8b7607fa61dc60914f130de29490cc986304540954c298082436a613c1750539309618683030531307e1358664958b172c5624c1d84d200823d7c7af0edd306627a814e97bb1b345ee4c158ea21f3a607cf3b1f020c4a571c34315c5302e0c082ac95c70d045714c078a5a14a43684c0590961df2143c331050d2fee50a80bd14f12fe6022839097d7197c2a24be983a20cc40118f2b03f90a1e0ff828706252f96080814e97bf18642a24bdd8d9215125ebc0bd01b52f4e04e83cc979b173c5e64bd1866e02b41014bcf8c2e1e92361c4e3211d1ae635c86c30a892f3604e81ec8f3308543cc87c697931d8c4004bc78c1e184c2a2482d869220b25e2c57722692f0619190c497730eac7bd49c58ad22712027c557009d2ec618f8e648e170cc4781406980d20462384c0592029195e38486568b731c2c2dc4b9d84962e725d6c32317351f7e19a87de828b0c9c0a24ba5806e3ff20efc05f03bd2e8e192905090ef0dc443b43f58ace0fd20d6c28b0359061e2b48186973f0cbc82e483f89ee41ea039c0731eb9012e025883e90270d2c7dd88130e452e761a8861903223d025cdc4e121a12e660c9806103892e5607f814e9727136c079832702852e460c6900c96e71ae436190c8823f140c08f4b7189ce102428c4b4b862e090c1ab49c5871213d4848485789ba423a2cac4e10b29214e5dd84cc909b091442a482d84aa3cd41b141f3869a07ca3efc68d0e291f66186830102ea07fa3a0c3311c7a3c0a0a2c4e3028919ee12c8d4e8bf317e47dc45a18a0e05622cac09b028915c61a886150e410fe635d90a687eb010c0fd817e87c70f541f184cc855f158c87e42ad855e0be415642b586a2031a0fac7090e161d0a0d6c0e30fc1061e0248f7e827704545214081827204ec1fc404f84fa05c2013c023004e04dc016c25d02a5009e0138bab188a0fd45d2804f000a43dc0c3802d202e020441e402d804e2eac622802d0a6614a4011854d0a9e2e8c5ce81f52201061e0138bab0046061c2a78b9d035a1b9c5d0418787ea009c5d58c45009e001487b8ba5005a061c040c081174d061e026856f0f0e1f7c41e8fe9073a167c2ca8bad07fa18245cc818700d62e7a027c3f5174a00b42998529004e2eac6228139060a0c3c09d8fa5174e1d042b8910f07563e2c022804907ba2ea48728b95173617fc2fd8389220e013c3868425175e0a7c3bf827d10ae0ad42cd867a8ae3009c5d5802d1f4a1d045d3802307ea2e942b8856f01021e1c3ef883d1fd20e742d085951e8a2eb41fe8b988e8315342a790e48b2b163c2c58b9f17621aac42c4081805a14cc2948027175631147a8877b0102013c2ff457180be016c8998b9e87eb00b42c6830b098a164439343a5800a3dba15ac137138a026c58d402d805a4382040c3dd010100b601691028183302c0c3408197460f141f0915500622e52027c0271756008c62281dd03f207d45ca8b9d005e20b2016cc450b76009c5d5804f005a0dc443b8ba8805b443c2b2802c809f2e9c04080271756008c6228305097e03045d787170dc22dcc5b887311696094412b9151210a013a060cc450b76158c32c88b3115e1512040c0810d7a3a2a040c6d3188a013c2b28080809f2e9462285bb004e2eac0118ba3221e153480b883b009e452c5cf4081988a16ec87f8305097e0e2487785fa805b0dbc18284bf21ee002c8a98ba6804f311401190e10b06190c84a824b21c2008c62286430b06440c2dd855b060a12fc2fe87170dd616ca012c5850e4d008e01380231752304c1d28027188a04dc09d9149015e03041c081dd004a3e94026806700ca015c01691230b060ad2016c13b026e02bc0ee8ff7078a00b46194025988a0e941c0802500fd00b62ac8c4a804b0e947fb8c45027604dc05785e503ba00948a4804d00ca018404082b4804f00b4013806707e900b60118741174d009e3a0802700462e9a013c3f50e8230ec3a0806117ae009c3a08c2100ca018c02683a5188a04dc09d802d18260e0405780b1018230cc0ee83c500ae1534625402d86d231141d58c33182a2fec2b288630702057c3dc844517721e1c0168bea804f1d040138c4287eb42c488f43a5800a00e488f404f8b02017c0648fed030d009e622855b098a0c2c013804f0b1216cc3788722809f009c622855b009e160c1d2911d0b66447c0fd86fb21620702027cc13009e001409b813b07ea077405743f5988a013c002804d22920e0415acc45026e04ec05781fb00ae30cc0988779019244c2098c0370ab23f4a027c023188a)))) (q (q (q (ReplayFast.packedGroup 6 0x204a6aac1931a7f2a545498729152d2afe7dd8505157d34b66ac86e31af931868048d58957f127c5fd8d5a8f770ba417782728e87018406246b18ace05fa2bfc5a90e0514762088d4c8327064c0aa815907d30cb48a4419382b209441a582f50326031c833811b17f628fc435911505c30b44698419382aa0cb41a582f5012a094412b81370d7e060c4f2901b0986031c5fd8a9303de064c16482c7034a06548a6826f0e061bfc30d90470a561a94221841107d21d0c6b741ef802e09b40f7419384a22fec1a580c720ce0464002804d0326018c03882e108223502170c25705ea025415186bf04a2031c5fd8d3f06a61b4c6aa857f1fde1e1c3c58f510f76207c17086b10a3a195455f8c6120e2104402b82771a553186696812718c12afe1288bfb02aa031c04a82570292042455f8d5b882235aa55fc425088a111c6b28cd318c22afc018809d070935562088d749a7f1b4c6ae8d3f1aaa15fc42c878b103e1ac432a8d591ab641c437b81c682f70bcc0bd417782ee3f2a8bac007000a030a5f5cf2f17d613327bec4b90a0a3df438b51738bea1a2438a51718cc209ca8b7c3370f2d2e562788337014e2e528b6c09b1e2216528b5c6c5023145a61979123868e448a5bfc32f21dd2b6618a82828e871d0c5bf8ad8a2cf07e412f5165883e13328b1c6b7083e12128b0cc19216144ce07a90788e93073c18e87489f5f17c45e8497f84ae158c09b834903a23cec4bf83130cba06b42a2814f03220fd47a0822d0b063eba7dbc2d105052b5e0038fb6958b029c0a747438e86172456247438e862b5a055c1770155445e19c91168f370064009879a92ff25fc899915f86720c4a8aec2ed0589456e0bc8200a2b30efc8a2515789da10441f750158b5a40528aac1fd0b76159c2fd4f89863e3e240a15153811a0f0a8a8c5e30bea2f7281fc6bd207d452e16882aa88af13b426683d708ad36ee1a28dba9e933d245d845f782f217dc10040ab815607f28a4c34b2211451e331842104e53ebe0fe8faf038944e6125818d069a3d0289ac07f038109c61388312a267150400f8272a263005c00480b0a25f005c05845f9867217e2896c16102c6070a891c2eb06c543be27790ee9f1303dc7c4511d84ae0cac87f503f892640fa88dc5ed0e25445604a8a2aa21f006400580aea20713cc881403d838600f40e4510d89c20f32885c34904a2442617a8362a20f0cbc38b51038be6440634487129f0b13cc7dc87170bc217cc7c250ff868e19ce17483628cd7065416445278cd619cc29350f98d161c4a5cdc23d188e2e6a17ec7ab05f92e465c881f290cb0d1c35f886497230c345c841a183421dca10cc341169500f601e9070842f09bc33f8ff480f7086403d4213842e0bec10950f58ac2080285ec68f0cfe2f7a829c55d0d4940362718bb09ff71a3c3824143863e137407b81429edb09547b64fcf8aba1a7a7c4cf4905053d3e347854490e3138c1938871028939ae00c800b0161375e1ba836f089d37160218041052d2f7e30b8bde99e300140824c3b9ad634540668ca89833003c00280b297e30d247a74b7d8036003405748c5a0563f4204ac09502b11d0e2e78b7c812b1d0c12880948e870564177874290d70454545453b8a7614cc3684839a11a1c8428285930da11d0e3a181589017141439347bf9cd6382c0f48cf0846708cc829822e8f37030c85e47818a6617f23a1c0950e230ca47b6466d866a40f22dcc4ed1f1115be6468d4d019a33da04acdd7012912d63558dc484c3108426641a1890604aa0c1c34f101504d614b856b0535044e89681ec812f16c437f409582b2055419981371ff602547e49047107e158c346868506963cec063809717f6232c54a8a3f10260b64282849b1ab1025e342868d0ac606842df81db00363f3a04aca97142a43e47fd90f502aa0ccc1a58363046e40345fd8c3b012a099c14c819910d5025654985cb118a23241928707039e0ccc09b8275147e0d1410a879b0f3a1e843c987111072306487d8093012a025c0b4855704c22f9414e81710f7e2a0c3bc8781096a04d433685b90006060c3a1804d022615bc7b28f6717e143ee14c831302d207340f5500d952e055419990f506960d8c11b90f90cce3fec1928a15039e2a4c61d85cb17f61c443cd821504260d140c08a3f10d73fb4806471186661e4c43588390e22024c26d8be5150543e67fd89fca1ef20f42ce50f582aa0ccc86d50f18386072c0328f66903b311c0f6418585aa0d5a0c1c18503062072876c4931e3d43ae35f82c6974713740798434957f01f455f486f864a2e8c4378bcca1cb171c7dc50db84ba435286bc5b10ca121c63bb8870a1ab0d2c1b140d581320352869c5630aba19227d2c60d1f4900962c18024a1a302f406c4fcf869e099c34b90a317ba3f3a866c1d1049607fa788cf1101b91ece3d9812ea14f137485350c589ba0c64853c0f3028542860308065045907ee198829503f6053a848ce2d06c542160799078a0f70d241268362a0e7026c0a05065864e16527fdcffb20bb0d2c0ac4f21864e3c82828c41f0d6e1a0460f50438a0a423281bc3ab1941405e13382c29ff73fec6ebc2ef02b1324e6eb870f1ba521c643887109923324c3878c909ff705647fd833106c540562d38544a01b2a543948a929ffb108c26640d5828a3c4406a4ffb84ae) (ReplayFast.packedGroup 6 0x15a428b8ced1a421ee40a3c6e12065043e6658cd10756332466783a3007e450c1c58511198e1c4c669849703c61c3c3708ade80b7102405a861d00b6153c0ce8577021e167c668883d03c61dec0a3419d8a9e33bc67581e30aea407c0a3405b8812187402d8cef19a2339408783a30a9a342a02dc61d0a92016c6758ccb021f0164087405b80b6145c667405b8a92187402d810f02db145c676410f84160302062c3a1081202d410a863b0c6e1874062819d077a46cc087851719c5043e2ba8369016a05742a7859f107a20ec7a8877b1faa07d40a381e3177e334402d8c09073a0fdc1fd816d006e043c8228ba482db01948598d0a828f2aec4d88abd02da3f4c09883bb09c20c7c019814707950ef60ce91b30756145c68f8d09007e0e341c58569034e139438987051a421c3c3708adf04cb078c67142158c7e46ba062c0650456031202ac409016a18ec31b863f0c3a303402a8cfb19d233f410a83af076233d46798cf90b1a08848118491000a0e2a10acbb50c0e085467a858d0442408c00787d7177633e210ac57700a62f1441d80c908e63f5441e85490182057c1b488051fce13fc1a288490a9202f447081cf042a330c3ce84ad07760ef42e888350e1e0994356865680ab303420480b50c7618dc303861d109e2edc8398517016a03442ba805506d246546768549178a030441d823b1faa2af44708fe6a0e7102431d8bbd816a46c25dbc3af2361213e20480b50c76213c8d9858d0442408c00780050fae2edc5de8d1d177714441c14bb787622eec288849107162edc1c14bbb8a0234245dd838b071a052c688c5691e3d213e6068409016a18ec31b861d01a2213c689887319a1213e03b884f10e641ca427c0d119d6344466580530a92213c06051b38a2e343a606c4090c7e02d48d78409016a01dc60690738a2e2fe2606c22b018d238627f859f1076238455d89b103ea0eec2708ee102661fec3b087f30f8241cc1e58417181946c628b8d1ca35f145c67c51ad8b06163c0e251ab8dd6403a060c577018140f619a84e9207946a61a5872282e715640b94f2386623c8c781861a8f470c3c18582c28493017c1068ae70f4609228d3c7d103151b1636281169fcf16047f351a5824a37ba74fc0571d3e2dee13e8d9a95a72b4c2e78b7aa347140477a51a18652460c1b1519f89da113a0b9c173070933c60088cf0a1230cac848519d881a14628cdcec50e1e3b0a8ccccb70e1e32ea824c4e7209214628cbc4d109f608a483c51959a3e145c68c519389d6053a78fc4e509223c7a8c8c32f1eb9463e1a88720a31b161c811518b8bc21e927f6c2e71fd941ce270907298970bcc6255173867245ca5e7c1d9179d013e019804ea0b30c4401185c7060a080a7a7c02900ad397e038905884e304e4138417d8aba05f26bdc2991b160a5a6a1ce5f1a8635ec1068d4e9cbf397c7a78e40a3130bfc16351778abe45da8c3c56f01a2033c62a5185801e00140574f899f1239d27f1cfe317f3461462f80d3199d0f9e1f38bf89f133e246b54ffd9ffa43e664f90f91969461606780d118ad460e18382ff0531460600b8009016545fe0728104a22b058488a4be589ee1c6a20ec33317c903b620e80eca2fb01f4096517b87623ad28bcc4d710a945de02290b6980b30142e94ffd9ffa3b041d68ed6a22b05940ff50f98756328a7fec3af07623aaa301c1e303c23462246c563091a180a134c26904d63ff2849c16102c6071a804c1612011406604d899281db09a4076443f807e0e3221cc43f08713cde79b8e9aa013058c0e04fef9d963b8c1d78ca89f9715941c44bf98aca2fe27bec30705fe0a7a4cfc09d0132267a79ec2671e7935966b28f7c935f026c4d74aef84762bba60ec333026e3cec60e83129f1303446544f7d93e208ec5044e5f841e082c72f4f4f84223a126ecc5350a521a726b2c243047e27aa6aeccf903d2384a6aace69191e049c6cc4d3f89f6117a5fdcd59192e03346814b9d80fa31ca5cdc5410a6e1b4233fc67f1e9d2afe27790f89527027c2e68b9a92ff20fc80c90468f2f13bc7e187168e3b19d47c446738ab6158c37f451da2ae3e4c1f8422f851a0c4a0cdc1371aa9064e0ac819b032608dc0aa832d06960d8c177851d0e1a13dc41f9047045e1c842dd8a93048a090450a897f13f908be0aa851d107e411c2b184f7032608dc1a5832d06c60bbc09b8f3b033619645498d5d048a090438e8505056e285411782308a3b064c11b815507d234fa117c34b1f6a45c418981d113f9066e1a78155032608dc0ac832d0ce5064e0ac8abf03260554196834b21fe066c391850502362a5451f886b1bb21aac545419b957e0554196834b06c60bbc87f8193045e1474177834b065a04dc05d8bfb1f7a2e740e8871d062608b4330917103361b44210814d03f914761a58155065a04dc28e81d1062645c400b801101c6030c3cb840f1a991476063851c9aab13dc7bd422f957e0554196834b06c60bbc09b8f3b21fe064c6aa84f7107e411c32c85631aba1c742828f7d056e16141178bfb1ac908be118822f03ae030c002806120e207126b2c11b018e28fc4358d2e957f05640aa8d55208e064c1a5825106c22afc39087230b76141484980c717f62a5424f8c60957f055409b84f7208e20fc2b1833b06963cec32c8d5d018e1c7455f4d5d9e5e)) (q (ReplayFast.packedGroup 6 0xf5e0a7845108a601142b483d70719050607981408d5b0d2c40545fd861a0c0c14b4081801a020488f45d1801240a22a0c8070fe9003646886ad0a26143400690d9102d14f6281871e8a6f111c41f452f9f92126a1b9c34f0e490dbe1718f9483c3097487f410f865e442200fc34b0e41006e12e864e802b07a40f08e78801b006c46588370036232c006837306de005420484e7176e0fac2f88b7c802b00340a9825d0036232c35680151069006e087800d8a5e007c356800d003614dc41b853d015e174229ec4e919a20c1438c45378a6e236a297c6ad003e14f429785fd0a8224bc65c8b9b0a06232a497c537126a20dc49788ca926b007c29e852f0bfe1ab449a893b119524d629b892e8a8314f429789350bfd14de2a0801f0d5a14f4297853711a22e7c4c285fe92b3048c74d48ff89fa142229bcb7d0a6e174628185130a7a14bc2fe837306de3cbc1f88c450ba2262c47f85cd12b12616356893b8a2e332a29bc8cb197214da468c1550a8320dc4658cb90d5a128441b88cb197204dc2788f2f0a0a127a29bc9851322262a00fc8d112760cdc1a5853d0a6e186c126813703a20c4c00f85410f760d8a4c2c72f0e56261249dc8d1106e236a468c53d0a6e186c006801b11a202c46208cd319b624ec4654cdb99b620d43564cdb91a214f429b8cdb0c35334e29e85370c3623446698cd119b7092c00a4cd38a7a14dc30d88d1003600340588c4111b533462748816988307441a8853d0a5e007c2a0832b049a005410183130bf61eec66848db919632e449748d191a217e429e85370c361ab40a9824d1882236c46549918e5e1cd44c84c4186e60dbc27388170046145c6204a9386462a4a668c32f06c5333e2e68bc089db09342764ccb8a7a14bc1b9836f16fa0fac1f6893589e617f2497cccb125e1cd449a4ccb8e761ce44c24cc9824e3612663c24701b524ee49d892f0e66262a49dc72f127530161948c049973141c0ac850702aa32e41a5810f0d5a234439086ed107e236e39788da99730cb4087853d0a6e442c30d493b8e7624ea5cdcf2f06160c1439186ed0e2d22de1d78c9c915b429c07987b2821f437c087489f86721c6227ac74f10561422087c10f04ba22b2087c5a10a0e3e8c1a58507003e15048a490d521fe1eec8928313173618545cd86070a0e043c29e801b03b6055427a88b7113e1354269895897370d2c7dd87210a0a2e6a45dc505090d22de27e88ba913f14244128f59117622dc44f8c57817a3b82087c10f02a9309e1948c08981b0cb4604c25d229130161788362978b0b8c1b2496f888e053a459c34b062511667958362821f20fc19d84f712de053c00f800d1166043c22384591f1604225dfc5ed208d10c60a18f07086113d61b9836f0be213d217ec5ef20b509fe17e827e977b0cbc86a4bb58696419a4b7c00d003646447bf80b292a70cec0a748e9865223a248ac267069e43aa47bd0e7038d1f663ec870a91d3099c171829a91c3099c1718347058521e61798c2689eb13d405683f090930d3c7f64015802a00347fb911e908f2e7c0a94837826e13ac40b4785849a3d2a356c10f116519a628084848c8f13a41e045d18ba2254c2e788f68ba317242e588e88b3f1ab473945798a02121a276c3491e990dd627485010a310dc60f18130821f2384087429583c2347a087c07d021d067e28284cc821f0a54386837106de2ef430e8bbf0a5e003400d8c9f19462f1432086470c76411c65b8c8f197216dc0878c81033e1e146448f5d0b3e211c41b80b118ad043e2a8803703c630140874295977e2ed414a840a86cb0ca486a4295878a2ef430e852f06e200341b9854106de0dd400d8c09193e328c5e286410c7632dc65c85790b6e245413a83650d3a10942768f6102020fc414a80af190207740b9c03702e50d961b78c9f196e15441e283651092466465d899110f225bc2e886691e2d245629785410d3e21248cc8cbb132225bc33a891498132ef42d88bc586e20dbc87c4bbd976a10445df41f987c207e40594bb5977a2efc1b9837517692efe654837106de3ad41d68eca977b0dc41b7911117512eee12e9108976f139c85c4bb58a2a2e9628784cc95bf0ec481b45d9866205d42ec8f32957b099c1988faa95770cac12b91489363213c83248e1802a003403f484f813634a2424c4ed1bad20f63b98807085d20d628988178a063cba402c50316e11e762c5863921291ab6744845d1b9d195e29485330bfd167e06490108b030f9c0c3814e8aa700fc41944b788a23c2422943fb8aa6043a1f2c50308210ef62749106873b1b8431583e4842b014c060416d882e12dc83c4147902e1422062c70f0a35016e2c087090fa204c202ac63b00aa10245de405580aa102405a805b0a2e315a02dc409016a18dc30e83a1018a016c03090b3028e05b46898cef1a1615d42a6859f042a20ea0b6c549016a051c28b816d0aee167c41d8d0f042b01847cf800700fd051e03090b30739043e0f18fd280b703141d08409016a085431d86370c3a016c087839d007e0e342b481470a8e349c6898cef0dc215d40ced0330f71051e1d0839d007e0e342b483a30a92067466d8e090f72051c673439da3660eac1ce419d8a920e840f183bd19d615dc3dc87870ef604c40ce8d04877b15d41d5819d073b145c68441f5801e0f0a0cec03f071a) (ReplayFast.packedGroup 6 0x1cb446948a185ca333244cc23906ad224e279911a842314042488518841f08441078e3e8d8b1b1405b879b05e60a640ac479b8d8a1e6c44c88a1016e054c4698291107e224a450c8d3117a1e6c19a88990016006445084f7029e02cc19a87371eba233245ec8d711a61cb444c48b39166263439b898691671cb43988980914b0ccc8c94899816e22a23cdc79b0d8a02dc17b486f9a5225dc396897a8f371b14172889911420d3c05b88df120e24c429885431e5e24dc34f8671114a1e6c480823b039e21bc395891f124e102473e48a5816e1ca449548a1816e054a44cc8d3016e054c1a78f2f11271cb446b488f86ae1ce4571447988f2127a3dfc4f712a502de1a5800b02ca004c0b380190f7e0cbc79783130046447c2e38fb9016d1efe3df81650026059c1ae88928f7f22843df889911e623f4194888f11f20a6439788ee911f23f419485310a861b4c784869f111d2266896832911fa14c42a185b10d3e23e478b888f86522374196872b11de223c78382dd1b3d1efe3df88a091270c4c09b910f223d1efe1968329116601dc452816302ce058488788c1053244b42d887bf117a1bac37b915d11c6224c44c897b130e026484d82451e21224e1968329001600742e5890d1126040c07882d11b39238e48e85cb12311efe19488c1225a16c419687bf0e1e026444c47bf8b8e058447187bf19ba1c3c13c891291c71c3c3178986918314c42a181610d3e22f447188eb03c6230466f48eb8b8e058446087be91c705840f481e51c16230638786e3131922f645e81e903ca386245ecce703c633fa459c8b3114305940b388a10625229601188a51e7522ce1ae9008915f002c009807e914b0d7436248a18016004c00c8137015e447a447c00b003a05440814887827a054a362c1630016004c0b091348533221c24a82990a62004c00e85430d8a1a9466886bd022e1bf47bc848a8d8b221c362853900263dba362c4950a02004c00e8ef50d8a0e9a445c6670505221e443801d002604644608cd10016004c45e88a5092e0454457807f1739221e443800b003a109408485310a860a6435288a111ae19dc0b18d93002600746688117114a361c08a82a911821af46de488781ea2282441c4e5092e146214cc2990a2e002c009807f111614e424a8f5f092e14c485b801d0212221c484888f01e622cc4414887892a125c298800b216e004c29c8f5f00fe145c07a888f1282105c459888717ce10c43338f8711c6026466a48b38016004c03f84e90a72058c0b0833b107e053c22a86f911ed223e6348da5075a3682445c299092e22f214cc2991e5e420c41f833b114213a4005801d021205440a78455117a22a4333833f062a233407a82db048e0d5c3e487a915b2098c66888a488ab002c00c8ec91eba02ca14cc8a10016007408184551116223c078816502ce2f9c4598bb3053122ce04c809b11d617e44a4488f82ca059c07b8bed02a60cbc459445589d21a2c22984551b81222e00e800b020622845f7888f01ea222a5f7cb7f02a5222e0b2816717da0a660a9832f06260d6414c487d90fa0274445445597de14c4005868b071a11525f7cabf0d160f7422a4be78016006405785f91cd52f8e2748b71081217b47c74be1907e0ef40a9429982a60a64161430b8a0a40fa161c16502ce22ca14cc00b003a04dc14c81030616228400e80130586045c0b1816117c230446018bf517ce0aa413e8c2f185a1bb46154be182c605845f0827717de0a945ff4be197c60a945f0430b914a0b0e1858163002600740b382c28533002c00e816702c20a6414b869302093cbe09b833b1e753cae03e812e9e2f23e4784c8dd0ce223f2783c8dd01e221f2162c50320c50b0e161916b0589382617f82c29baf34a449b872b126134a639987391319349e131914a9a431aec35a8991157d12f62ed84bd0e4a12e426187190606171225ec2ff06121c6425e85c49a272dcc7d44d0b8d9633b2666c18d1f2915be2b7918718ba034c66641279a1631c46ed81271b05342e6858c69024a366a685c12302423252058c00f000a02c2682c4ff072a101a0ecc1d9231533f62ae8f5699f720c406d4cf999a61c8a67ac6cb0d8e1512679cfe900123f4240ec099103a426a677c503235133b6282871e99d71d0c69b4ce9866a1c5a672c50309d21c8c66987248863137407b843080a700a4029914108e5338e38b84b9097e1c8c79d83f899b70ce488b91730e32178c2a24cd38b161c642dd810a99a31afc08f406d80da3dc2665c5bb0b1a151265cd0ef157e0c0417f876b0e4218444c84c418b62193a1d3c501074d307679e86d0981f01141f383910ad21c6a5efc5bd01120f0a006c00d18391e5e00687968cff003433f4bdd801a45425e3c00d1f092ede0068bde9737003485e4b7d801a303a5b9c00d17b92cae006900287f300341fc4b1d801a2dca58dc00d21f90abe00682ae8bbf00342ef4aab801a2f1a35cc00d0d71204e0068812955300348604991801a42a24c5c00d2191261600690a2927700347f84935801a3f72497c00d1f85208e0068822821700340854545801a1512010c00d00411166194845891b7141435e871e91a3111480048cb807e0e2a41bc83711962a9c2e48aa89197173c2e58b1a906f2c7455585cd165520d600690092029205e03f803b029d202e20c8491089d))) (q (q (ReplayFast.packedGroup 6 0x145c17b82ff1d2611d43914b138e5a251a56cc491130e13ac09b84950a020d9c1b4846f15b20a4c266838308d63acc75886d511a92b6627581370a020d9c1b4853d08ea11ac75884cd06ce0da44808eaf0e1e236234ec3c50922261c2758137092a14043028333138a2b6434e8089052614f47ab852b07851a761b38369099a0e0c32d846b1d661a742ae8ead0db6235256cc491092a0f144c386050666271427581370a02053c28b8ad90a7a434c7ab4ad99bb21b3c1e2860d162611d456c838296270d9c1b48ea895b3131c1e1800f1eca3dbc247498789d604dc280883f208e158c2ed88a90a7a18440b381630cb624041e18ad70f7d250e24884950fda0d9c1b68369128625a456c898700fa136441f8667076610b42be87e6931b263444b4987930e2252571c3891f9615a43894ad993061cb44c44987930e25a23aec07d06ce0da406e83b30fd21d724eac3c90a8210b23f6c9d5109e21ec30e83c506d20cec45c840d10462aac15a9047113a401c05e90950b1a359a3e7c7ed0f9d112e18c82db08962ec2555c35110452aa644d898712d9275639888d893770d4c443499189d214624c6c98712d5262e45f898786ce0db44c2c4dd01e620f4862498189c60d9c1b680f3107a2e4a495c36706da24aa4bdc15110f525de19d8822909f0d9c1b58f4509c2213a49bcf5d0676054a498c36906d61002497c4eb0781137e27184df111924ae079842e9123054444849158cde136c21648f3869e208a21ac3291fc110ce21984a5086923be50b80bd14f5014e154805291cf10142538508887b0f3c21e8f928f830dac1b687c091c7178400e474189d21be437a871705fe3142340c2d105aa2c3a301c4e90e3507ce8c19016802b180c00a417d849607ca065c5a902ea3c640be874103aa1a0400e40858456021406548df87ba3f2a3a8c09d039e08ec3a888f691bb0d2c19784f311a519e633c80f101ea275233cc9bb01e62c4a23cc27d0cf205c21fac6f10a2e11e2005c00b07e9235e005891491a7002c46948cd8016237a463c00b11dd22f600588f29167002c68948af8016332a454c00b19e921be0058cd2905f002c66d482380163392409c00b17d51e5e00587968337002c0cd467f801619fa3f1c00b17b91c2e0058bc68d8b002c5db46b980162e6a2fdc00b16e5177e0058b2a8a8b002c7bd43f980160fe22a1c00b163914fe00585de8a73002c555453180161ae2161c00b10250a660058aa882cf002c4c841658016262a0b1c00b1309058600587e28217002c41740b7801624ba02ec00b10450086005810a803b002c2a2401980160082009c05d210d0036852871680170034362853f0a62058c0b2801d02ce0584005801311ce0a6446e870b18963c644718f330d2630a42fd401380260562005c00b00270034362832b222a171c01182c2801702dc43788b31152140c00686c502ca05842da8137066e13ac88a81fd001614640a488af118e140c00685390a62058c0b2854302ce05840e081c505ee18d414f871f0d3a124460e400b801a058c00581650026058400c840900fe02cc0e2864103fd190e321904690fb0cd4351435f8a0212545b8400d86be094c05b88d710fa0034397835f04a224aa43ec733001b0d7c0c9825106be0d4405b800b02ca004c00c88b30532003443e435f86be22f405b88a911ae1cc446648c7869e3cea459c8b3125624dc3948930917b096445e835f86be0b0c2628fbb0a7e14e412e861a917b02dc46b825f118e25dc45e88a892ef058c005801302c216c414c82f300fe071a463c8c70e6622a2493c41909221222437cdd710de249a4a9c17921990fd61978bc6857b193c2dd865085770af415d8312851f0a3c1fa49498b5e3fea4a0c08907a61f5a490c24f1e71247e19d8be4923b15742ad871292330e3485b843787b60f3c21b84cc823b0024002811c922b34843458cb8922736740908c96802b005467b414189ba0502108c4e504210e9e24883a6921b0cac83d436f868e0dba405c4e5101524261738914920f15748d5490187b22f7a41cc4ff1cc9053609b814c83df04e40f7430f86a220e2134c30f04d112d616c84b491fb0b6461848f989fe38f247bc325179905f62ad817c90cb0bac43248f38a0a33d439148ef8a0a237e197834b11a733e47dd479b86a20c4a167c2cf04c62b6205bc0b720ba02dc3cd4885847602f48bc479b9e5e055222ac25d02b502de05b833b110a13a47649047107e11540a788e702c6002c00e81610f36190c3228647115e413c0e34885910a239c466873711a5230614882f6910b02dc0a888a890fb16d445440b78b6a22a405b8be711e6239c29c85310016004c2d9807f212502de5f3887d04ba02da43ec8f90b6a22145f388c111de247c76488df175a1dd43fb875f09c221f447b892111fa01543ee48fd82c2015c0f18cf721a2094c48048f98b6a22145f388c111de247c76488df175a1dd43fb84e110fa13a438c85c711ed230676485b517ce13a40b38161066a3f2438c8f5d0b8e21f4460829711e6237c442891f09c22eb43ba87f711ef0f3449048f386c202da460c00b003a041243ec8c110f923be47384e90a62150c2f6840917c60fb489d871291d718dc322823091cf40f414c40b782ca058419781fd016d238e0b3816106620a5a46ec2f30531230604c88e6917b) (ReplayFast.packedGroup 6 0x8e439b89748473014c27b88c71252141419d836706da3d747bf87e920c6137c478883f0d9e259c48183170cce245c11c842d05ae20343a9888e889f000446a87d710f600043bb87ed11b213c446387e9089d1fb639c87d700021ddc28287ed12da24e42688fbb0c0e0f2c4b147ed8fae1ce443d84f7118e22aa3f4d047107e176c05b87e78c22342a3ebc22911851dde1d485238e562352000c87b0452000429186af918614965da88aa8a47148c46c43cb89fa0f2a291c733075111ce3bb895e855f13f41ff4001867611cc0298523000225c44a68f5d055d000641f9047067643bc27b866d026e0004282839107ce0f8c3df84211f25148e19d90ef08e6014c357852309a2137c4b885251251148e19d90ef0d5e20fc333805306ce0db421688031eb2230c46d8bb50a46181c494877789fa1a72357c94b12ca2494292c50511b9148e5da892288e70cec27b836706da0dac1e29047107e43bc2e386670b02137c00089d512c90abe39d8972800319f42b186d30a4a0d9c000852306d21af446d88af055e3acc7558e490d5e44a442f8e8d20720a9c239475d8c22236a34ec36906d60ffa26fc05309be259c26c894e89bf1344269894a889f137c39d873913050f2e1b4836b09ea0ffa114c3a9045221ec2d188bf0796236426a844e87970cb45bf88d50e6a233c7ae83cb09a622d22d1c05302b1150627788cc89bf24cc39a892c88fb185489c4391867613dc60787bf0092061c1c88565123d08a643d822911b2136c02988c9089f1cbc46783cb80a6232427d836d06d222e41e58509113a20942b8880f0d5234fa1e5c36906d602f428487f9080108a61d484d109f60d9c1b6883f0cce08a421643a980a6232207fc36706da0dac07f40fb839e330a029c0fb115633bc354805d00a6230c4bd88d90266138c38383a909fe22e21d4c36d06d2168a07fc4d90796150421740538752014c248844f0eba03fc4a588810fce15f426f869c81ff1d741d48053092203fc44087e70fe622441b3836b013613841e540ff8752014c24a877701fe20240a884df113611f444b40ff81fe1d7622783a900a6124449e893f0eee1d744a3477789b20ea41b3836d06d62e7c1de85c70cce27523aec98102a2222234ec1511119113e0298491117e113c4c0844f09be20243f5869d1102251a34ec80d0eee20243f5844f0bf2215c44088e489bf1374495444f889e0ea40298495112e222444087e70afa11f402e889a88fb0d9c1b68914889f05441d4405380a60ea607d88aa80a7014c0a8805d078a137c46c836706d626c443d405380a622d2082c32f0bc20082029c50109ce14640a8805319de106423e810506ce16444218f6f002200141d48451186a113c08184cd0d36196428fc3bf00390ea620c83df079e214c26680cd17b505be0e383610389014e28084e70a320d9c291851f06d2014c0828cef08f63aac65183df07ba15b401f8d0f1db2389485b85690abe05bc76d8ed70ef61b8431590f683d30ba464b410586ce11f408283a11f75041664f8ba904f5014e28084e70a320544029847d03d20ea408241e98a020544273869d08fa41041b3848906de01c47b281e88d3b0d9c08381e888fb0d9c1b48c3d04f63aaa082c3670912121c2c88f6f0022001408281e98d3a368c5f6827a80a70d9c1b480531d5611ec677405388421404273851902a2148c28f836907be0f742b68fdf0d3a335c6c68db51b4e07a4820847d08f636446c280531b6d1a7603e888901e624fa26fc4df113613844ab4431804a16ca07dc69d01f60db445a875d0e5a23647ae889306060cec19a87dd0cce3e9443d88a30c2202dc21888be8ebb1a7439b88ce8db31404493469d8db21a7424a88d48d3b235466888c31162229c16a869c8db31d7407d86d9100a24f236cc0fb00fa22d4204836706d21b623aec8cf11aa334445388b106d20dac16a807d0d3a22e4461906711b60d44303889d017a331c5e484028d3b01f408a8881025a1db43f740ff8fd6220207dc3c50d3a03ec07f840d125d1b666548ecb0db23ad21ebd0231ee214a4002838c81ff1fb43ae80fb8fd21b3c281869d078a1ff409b84eb0a32241420c84cd126203ec30887d7001e005c4c640fb826e13ac2818419099a1b3c29e8d0b0e4a236c36382ff07ae040407f80fb128a14ac1e1800f131b045c7b78486928b1a7c4a1c38d101524c641f90470d2a176c31b88a90a7924163fe87e90d9e0f144c3890511b1246e3e2846f2325213e8118e8b12891ff6427887a8fd3230c2819063116222e444e84ff017a24c43fe87e9110122562c888428d3b213c34e887a8f8302f466145a38f82168a3aec84f11291a763ae869d1286246c24e88d9107e0a6437689458c2214f24a1c7ed119d246e281875d0d3a12740c189058a06418c44e823f06860c6c482835705aa229a482c7cd0fd622c4440c36706d201f41d9475d8eba125c46a475d826e140c3ae872d11b221fe41f90470f9f111c21c89010f7d1d76369849d0d3b250c24884950a02418c34e898d109e2224440872d047e2aa43ae8ec9013a21fa34ec9430a02418c3678491092a0f141b38369130e1a744a2898f1236241403e831b06820b5411f83b30f9e0d5a34ec49509220f144a189870d3a2b64367850106a60d9c1b482df162601f41d987ef0eda3cac07788a52326)) (q (ReplayFast.packedGroup 6 0xbec527813f02b20f2435a85f90a06091c81e910319a222ac3a989a506320d5c22590ef157e0bfc2f0814288971f243b089fb10ae2a0217dca4f048e0f240ac8737151e0b3e41f866706762aac81e9083059d04fe5468a4f0d6a2a341e48159149e112c1238cd105f62cf41a0813e85f705641e48a4f08961fbc274882f19a240f445582fb19a222ac12386ba85f7091c17d8341139a2abc7a28c4711391fbe1238cd10fde04fc6688247207a1fbc45586bb86320d5c3e487611e8a2692225c3c902b20cec55583c902b2420c41f8667149e40f412382cf8ff2334418c8a29062a0d5c3e487a9150228f407a82ce86330b5416d8b00827f40f458c89db0632112c07882db09ba0d5c5bc87c90d161d847c3880d027d1ad639b8a8e897b185425e9063097215c435d86b51162059c88047c189fa0eec3e048b5a2e60fe2458c3f9231d029e053801891570c6418a89c2914f20bc1a8833b026e3e2c453883f208e19f434486570d8a2df44f281ad04e646043df48a7867620fc881870b0cfa229a417d173105e445c453c6c50d76463a3ccc6090f31228e35a86c4913b02742e681ec913717d42f1801c912313f405e86091dc11abe3578890912725241fc4891954608fc55a48758a5a21d2447c0b11fe51fbe1a187ee911b13f453b480d901a027404d89b4901b2b0c04c89da8eef1cbc0c943c987922a422d1c09b0ff9149e16f82db164d0f2629383c90b460b143bb436986d242da293c5a3101a0f22000c0010a4d000e0008002901b20343968a8e901b0c6c5098cd10ff208fc53b8a3d14ba0b5403e8357182a2f5a3fcc34314251dde3988a8c8793168c3fc880d07920b143bb4427884e04623bbc5a3134a224c1e48777111e10242f8825b0ca20cac67790d50d5206d41008093028a1dcc3a680c714262a3c53b80bd11191dde44784090eed223e5098a7714ba27ec29d80bd00fa03523bbc25b0be2435a1e4c5a3134a223c44885031f8e3efc3628183064e297451e807d0eee22b41e48a808eef0b443bb8a28911f26944478890912f01f406d488f912e223c0a248978132225a449c9a50b46224c1628a6b20ca1dd43af809b142629dc05e80d700fa29721b3c32b06cd225e55d89fa9127269453590650eea1fdc04d84e3151a17241e68a7691232a343948a8e911f1dd43af8a13151a090450990d114ed2236195825b0be2435432882cd0b321ba43878d6e9113073c11d81ec9103096c86a487b8476073c47b480d8ff2054a3fecf1302891fe62d18151149d1fbe1a08ae08fdb0d1469347e3815a3e0a3ccc23f0686073c3cc8b4a8faf0bbc86a47778652442a2d1c5a302b11d4e1a08a3c8d5f090c57745a39516168c330ca910e5e2a322d1c155152209741f4872b151d14ee4fd823b1425149632290468a4713dc17e44d7a08e0a6431c84738d7614f21e5c33910450f2617a849712910ea6036823086db0cbc604436b981a05521b4c009084508ce0e883510c2a093c2b88f41046619842c9853f12410d9e12d9122855f21bc4578484828f141420c84ef0e261c6434a82ff060a22f485f872481ef15a41c44001875203dc303800109ae0f2c45c40f78a4a0ea407b88d50e6a233a07bc5a3003e0d9c1578fbb0972416c2e382fd0d5213e407b834b117a46440a383a9000223b44a68bc112b90d9e15785a30a4a0ea400083671f76007c25c85050a76416c3f185c70bc20da439a895512c2333c47d4369875200044a8895f178223d21b3c4bd055f23641d485250a4503fe197879681ef149400083a909ae04cc1b6836b01ee1d4c27e80ff131e1c1c83e40ff87521cac46c40f781fe14ac29485a300020ea426b832f0bce1a743cb905b0cce058c25c80f71f76256c30383ca81ef0ea42d1800109ae0d9c1b6836906d610b44018f5901ee3eec4858607055d03fe29585290b4614943bb832f0f2e0f244b580ff2156058c07b891081ff14ac3bb85290b460cbc3cb8525079225ac00085f50be623ec4aa809f01e603fa1e4c7770b4600041d484d706ce0dac39a86af0fae441c85584b90b8e3eec1e486070fe23d6423947d78a561ddc29485a3065e1e5c1d4873512d2058c07b890e8eef0ea43bb872b0e6a26223bbc5250752263c39789828ea7258c29283a90e562582357c5a30a4a0ea44c189510e56262419784f30be61c6234ec5e7215502de27780b70e2519b634988e88a4b19b429288c30cda168c35780010752135c0a385090d52209400f8f590c0e1a7445c414780020ea426b836d06d2051c69f46af875213ec35744c189ae142210bc67f0dfe16ac10b801c84df1afc0c184c104de406c4f286110c1a059c880801c84df09bc88c466d87521cec3998752847319b43ef83350d1a12ec25c85e70bb6338c1fc83070cca1c7c308816682870fe439140f7875200040a180f70ee6201c11c47538ea6236446b88ce8ea7262c000471d8d821adc00e454589de1c5c38983010be617842fd88b31fea1b1226fc72521c20bfc2a284cd0b7a1c62227c26305a61c721f3c60d097908a604980ef0f7d074e0ea81d310cd02a645488bd19da0d442c6861a80a70cec11489c500a61efa051c0a30152006216bc55d0ab6247a11cc36706da134421742298092362c7c6891e80a70f9c48f400190f608a402980010eee113c4be897100a613dc463892912f2) (ReplayFast.packedGroup 6 0x95c138856f015a0552143c5a1050e415a464c8ab14310a1e06382868d8f16b400e453f9b4204846f042879192168419590ff0a7e160c89088c90b42141c143834b0c1a16b445e428792220cac30d834b04e207541b1891f050e1b1a29fc8c90b420cac87f853e922f0d2c45e453f8a0e14fc0aa46c792220cac207850506961c8c2b791310d0114fe46485a10a0e1b1c29f827186560d2c1b182710366245a363c5a10a0e232448f853f8a0a0d2c39186110d8e14fc2058650923f2444195840f0a0a0d2c2b7836304e2053417791471e05245e0ea8c3e922b0d1c7cd47d18fa20fea138d145046902ae13c8b7a8123074405581d10fa6063c362827101211eee12681d106561eea488c0231826243e2e3913c921719d454449058ab643d2481cd57019e3402046c08d20fd23ee6ab8e6701a232522fec1750bfa3cca478c41911ea23c403f48f790b6362c38d48f5807e00ec22848f180c6019c77a4197832e121a3e7d0410f9d23b625d84b90c8a313c24347cf8f9e161c0e447cf83921f3c0e048d7a05602c446b48e582f2071246ec3df04011eee3c287bb03fd23668b1801c91af44bc08b471d8e061c74382478382721e0a329c6530401235605890b08aff0bd42bf48d3817a29d2467cd991cd2048c6e7471d8ad61c72464c2570b41230e6d48ca9024237ba45fc4bb0c8a3a9c24245678406159c0fe48b98cb6414a45bd147062513d627a8ee0915702f453e48a795ea1cac579489d84c603c47db486796662cbc1bc8b2c90af292c05e8a089083141483147f984b2435a3f7c8a919d91b0627e83bb08010c2e24984190a0a1af41858ced1e521212225c4930d82112a3e7c5610b651eee0218ff884c304e413040a583660802048c091014a00623cdc56d1f1a08123a9c1d10f351a06363868104e63c0c45446818a5214b429582731f9919ae2e091528c271a04309866b16710bf617e8a868d77091c11f8a168d6b451439246af848e08fc57c46818c261a0234cc17504b23c62340c2df05b62c1233fc2d5168919ae16e8afe8c8f191c5878b6b0cee2d7a323cb61162219bc5854645897640822e2c5c50039184e16c86808123024400c459783a2092c0fe453ba1162b7c45b8ea88a4f107c244444d8a6a14a4352444b883219fc38e8387233d024649d8090814f074412580a6885300ec3df43eb883e199200bc0170842219a0bbc00702121efa053c33702ed028605080a687d313442698a6885fb19dc3378a2e85230a4454e873515350a46397872b15310a3e0fe82010ab610a20d6c507001b0554005c00d046e0f24005813f09ee416c41f82fd232204dc19790ff05223db40d69181051e0fa20d6c13f00160f2419782910692003411b90ff09ee20fc17e81370f7e42ec0d64291879204fc005800d09ee0bf429d41ad835a0c4c0eb82908517001c007807f0add00361e4813f001620fc27b905b001a0cbc1458f6d051e09548c882fd230204dc87f83e9856e021c148419183220712148c13f07920cbc7b684f720b6176c41f857105221614010428b827e0f24005919109ee0bf4006918120b620fc09b81f1065e097487f828b056f0d641778840851709745de41f78bf615c2006c3c90f7e04fc005883f02a20a2c7d3832f001a09541a484f705fa42ec82d813721fe06b418981d7079204fc19782551eda07dc148c2550ae2185415b864f11d63c740b7428b879204fc005832f001a0d245dd41058022001408440e387f2184400f400d879204fc00587bf01c6054441f84f705fa42ec0068fa7020907de3208e74820b449c0638d4e801b0cbc87f8b7f05ea16c47eb800c81c704fc12e800b827e0544005828b0325002e00583e9027d002e09f82510792002c3df84f720b6171c0a8819306b60d8411b8093224e03643ad87f314ee42d453585e103ee0a2c27b905b107e158c5bf85a907f2003624c8702801704fc0058349029205441e484f7065e234c88384c30632038c12883eb079213dc09f9107177a0a4418c80e3045e3e9c82d8563069204dc197909d0d460414006918f044e3f8c1d4c03b0212004403f428b951a1cd454740e3879213dc09f91070692416c2b18137065e17fc30b9089003e0a2c07187e105630ac45f8431989ee0d2409b832f03a224348af800d01c60c62117c4f7114d002e09f834b045e002c09f8151079213dc1d4910687d7113420883ea87533e9c06391271ab507de82d8105212a1c82005c3c909ee04dc09f832f16fe3e2c82d800b220617e441f85e103ee042400385d103b60c4c3f082eb0a6219aa117c0c7224e04fc0a883c909ee103c883822f1f4e35aa117c83f0d1213dc82d8f8b026e0cbc55d86570bfe42542df801f13ca08ba0fbc01701c607da18cc1370f76457a0a1cd151cea033c6b5410f84ae043a09fc3c9027e24dc0a142fb9a36341c2158cd48287054c1e48159027e3b2416286af224e031c19d88f30a06050c52790470bb620fc09b82fb0a4e0bdc6a386390c8a1c7c323819b0f9e427217dc3c902b204fc1629127018e0cec47985030286411c2ed883f0d32058c1c886110e3e16442c283c902b2046c76482c50d5e0bec24e864685f719146978d491aa2352c1d58e228287293c1e48159027e20fc764903d053216940a182370d5e184c0c8803d07520b3e377859682870b3c1e4413f951a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c29184f7107e038c333808702360c640288fc90472247c1c886111bc6007c6fe85930b2216146e48de71bf20eac2a6910504ba373a028c31907ce24cc30e8215094a29c451b8a2313ea0fa435582d904c60c7407f84610c22204440c880f003e1ea43b687b710c2164c2c88281025a45f469382ad0dd201442a783450181085618c893314e228dc51189f50d560b64131831d0a12209441388290f621ea4241874d1a4e0ab4140812d22fa1ba41a2854f0429021e2df80868a83043c792832d06962eec496452f85a206860d08bb089f312943aa44d385b22d4223cc55708f10c6608a8a3685c70f9c48f8529063101ee17186bf2246279403d85c306dd021e27b833b03ee021a1fec3fd137a03d44ec43fd81e203cc58b43198c2222ca15bc2db062a0d5a087d0df021d076e18b83431131043e0ed8f2507fa1684258800b0a0e103c27b88cd09f2411c41f85630cce134c2848825104e3d643f9852f021e17fc2dd801f06323e2c5bf82b7045e0a84376893b0d96198218cc735125602742a0410f89a613dc46684f90a12209c3f988251eb20d2c08783188cc3224451c43198e6a411c2e38a7d216a2244049831909e914be26984f7119a13e428488270fe6411c2e3883f0a0e29ec1e68093013a1efc4ff8abb06323e9c47780c71ad50ff60ed85a109a612c4148866109f60ff43978509104e1fcc55d8485140629fc04e90b487fb12c4330829115362aec4ff84fb09a6142441387f317a629ea15bc32f03063e5c4f284b90d12425c82d41a181e20682124c32b1101076e28381590a0e3c94196824907ce13dc0ed86150ae2095401081f18b0a102c32741db9e4a13dc1f38f7f0a0e12c400680c703e208e42df891f0236076c3088115003e37f469b85910b26379c6e483fd1c2107c6792883f208e3dfc19681370a0e12c400684fb09a6021c0ed81150a1220a4241825d177a0b3409580ef0f7e46040f882b683b7134c50389ef106228e2043d0470bce0f9c7bf832d026e0d2c459861103de03fc0b3891503b6001c04342499e4a0cb409b85070962003427d834b0a5e092483186150ae208cc25c86a917760cb47b682cd04aa134c284882510521ec4241812b01de053c60c8ff303c208c46058922849314bc792832d0a0e12c400684fb1812031c30e84d31252133c2848831017a20947ac87b118ae1b04303801f04ba078435490d50236248c1668d2f04920ab2297cf25065a141c258800d06962eec0f08115124505de459861103de1e5c0b38f9b1ed605dc0ed4239847214ba4a2c1151465085e35f89e505ce18343088217093241ba3efc32d03c1025e34687df05ce179c2ed8531012d24fe33b9132927b0b9480b41f787ce07dc2f387188fdb091455c436fa28a186c2c7836e8d9704546f74697822a1fb2291c52302a908ce11987528b7f20fc34b9047026e0ca479e8bc50b7e1b2c31c88b281c7411c27b91070ac6038c14c493b940a24dc5084939947624de07a9196926713f4533493194de1cd453844ef89de430c0a34927883e4462258c4b10a0e14141a8906d1082410c39182910c2e18640cd815491ef0ca41778bf0918f3e8c891489d95a21724566488585aa290a365c4f7208e195c48f469d81de3e822a0ca0114fa173485a44f5942e1cd450c44b189621f042d044b18b422ed425884cf94361cac50c44b3865e0782258c5a10962133c26984d5118e29ca258c5a1046a2ed4282834b0d9e1c8c7dd86cb09ea24b4463854109ee22742588927110a23da258c23b039e231c27b85050a82181c5da86810e2a1a74333893113ae27644ef89cb137a13f405e834505b20c7413180f5198612cc2584931a11e22143b98b3b162a1eac25e489d8d9e2ab44d98ac915821cd4227889d158d24b6539872b14e113d62d087c109e924ae4ff873514011f0646384f71e4913d62d085051f76181c5da823509ea08ec0e785051f76181c3678bb512460d143e0892994fe1cac53e44f594021cac56884fd017a13d2418c4fd1061249e4ee873513bd2496501872b1401248e521872b1489248627b88c691ef2dd439a8b76913b1c54553420f813a4062106c89d041e35341068d40890b17242e68a02832f065c242489d9cf6395c1058d708d23012447b431986321efa065c2f3019510a62148690897b0c7c44e422f897a08ba071c53301c510d61a384348eef18743bb41ad846a06b20bec1d102f922a63758cfc91430d344504711849a1c4240ec3231039066e19d819a8e2b0f9c19a891f02c612ec38a85e702ce22a460f491f866a058c38b473b8e721cec57c490d921a2bca418c5091062027411d90d0921f075445e490d8e6a2bc245bc0f316151a463488af1048a2a7a348c24104762ada2f2d0510d220072214c247047e090c552404382fe011c02187be807300e421440878212021c3df44ed83863ddc0e442d78046243c82c42878b0e1212138c2d70b6508d61388841046a1684138824d03a20cac28387d302aa2f442f28916846b141c20785a104e209344888287069207441958fb506262434177832b049a43fc1a4917104690a1e195824d122243fc0e88349121a0bbc45b8fbd09da069c2b78505050e053489846818c1a245a143c7230d021c92138c28704e21684283815504ae3ebc3f181d502f2245a138c5a1050e141c2089057018e) (ReplayFast.packedGroup 6 0x28640b7c609086902de0638735142e23bc5e182aa80f33c9c0bf800d04ea1b3c03c862d107e002c333893703121cd40b780b7150d062625680b7150905be41f90470ac60d2c157832f12fe217432b801f0d060ac45be407985463c9c0bf800d04ea18b4495883f208e010c18e85c70ac6043c0eb8a9914fa28645388245017a073c30485e10b9a22cc39091210b1e05bc25384050ff620047ac87930ec61e8442881eb112e036c109863300f205ac0c441d7801a05fc41f90470ac6171c333831d0e6a0b7450b8a7b095a073c11d85e10b9a22cc39086072242163c3cf82f902de129c20287fb0f261ea40f68229050505be3f3807702dd05fe148800d8b42175c79285a1069604dc1968663049215c430a8841040a078413a8f6d0236301c1e482550a0e2494491800d022a096c7da917522e205fc18981d7044a030c030816f093e37bc6e18dcf0c82078c6fd425b846206a40d3864b0c9e0f8434642498b420cb40f082490cc6168412d90570c0e24a44928923086a133a12dc2490b42198c12e80c70a0e249449484cf017a08ec24f8d4e849316843318249046a031c12d8507001a02b43f181b30d1b127c7f14663981a1682322c5ad0e6516ee5168735145d09ce833830704e60bfc35e88db0b76191434487168c1f183c38e4217842e290a316c9ab0e6a26a2313ca310e5e28b2163c3012311065616382c906020654385462394621cac517452f800a3d9a27ec8b709c303c407a89d089bf045429744ad821e29ba1ffc4ad07fd11be82186171179101627e840482ef11bc0bb4215977e085226ec4dd210911e676484e087cf136c49f42af860a0f9a139c6b7124d03ae0758272821f0f14087422b855e1c62048c22b012110f61ed843c827312e445f40178272005a14ac4df0e3d09960198478802b005402b41e5852a35740f28264852b38e414a8e828c3f39347608e351bc517962b1869e89a30d0c50d44af8676411c2f0879687e73a6c0f18e6685570d1413184fb05a61aac1f982ab095e1ed2260c0451e69126e2e3802307c50dbe27b90470bb6247a15dc20f133e27d20d6cc190f7d014613a80510a0e23dc0ac419989f62232076c663098101ee65e8c7308ba328a03ac61f00ea188c3138ef880eb3c043168efa80a3168402880750a0e01ea03ac5a100a213d40d686df00e9028e6648c7280eb0d2c602845b02361a3407182f10a0e055415d869301da1074080829d014606640d881af0e0a1bfc063887700e90aee55d82bb06de04541a284fb0a12126c354801f0c0e17943978a7b0f3e27fa24dc4fb104a203c79684d115110dbe520872f148901460d685a109ea014424d874923220dba24dc49b0e931b7c148449b80a23f2424d405180a213ce08789308937116c283849b0236464406384f31a6e22ac39a88ee89e7045409d82178e6a290203dc329042e01ea268c72f15090dbe1a5832909e60f9c82d836f0b9a007a0d6c1ad09a216842eb83c8835b13d42d084d106522a3400583c9134a09040d689fb15261d248728a6a8e7708ec42a47338bd219422f2c5e5140513462d08bb50b42134436fc3290e65179653f8435148913463e08290832f1b7c0cb44c5a0a21af43ae88db0c1a179400e85ab0df90aee26a84d1151101ee4848183109201ec26282ba8e430d3c30d872089eb13d450245d7a322003227ac5a109ea309c3468a170e5e286a10bc6cf042d13d62eb84f5001a46442674739846e1f5a399c2ef21b5175e2eb873b1219175e02885d7114e1ce439946638ffe426a139c66304e51fa604d8099154d170e33789c088c304543558460880b02f42024435868a1e7a1b7c36f0b8610d23cfc23b039e13f405e901319861e7c253882111fd1f9e05e8cfb11fd1cce3998afc8e93073c40e468d8d1a20fc79246738ce63d0a1f9c263068a1d241f947a78d9a1b240b2851e84ff098c1a2827e8edb241c80785630c951dae84a85291e851d5643a84228a3f0fb47cc83870a3d1c8e024838c8e2b01c408c46cb882630dc35240e181c23f7a360c309121d1a562c5801c87cf12fc26283e721c11986002810282ef3f2c0bb45ff860238222efc1150bbd13e6078812b09f206822fdc419033d177e07888fd0d5613fc29784f989f21d9a2a2c5c107e102de05b85450bc217cc34186c5116502de5e78545016e1a5430c88b283b30d4488185df0e160c042fd86c503b200722fdc67d0ed5177e2998619116117362f085f30bf50ade16d8f31056d0f9e437872280870cec27b87a7008500861f3857120c612e401045bf8fce1c522ddc48b0c8a22bc38c459186a220bc25c908d0e46185c45a44ef883213ba0a3c339028e178c3cb45578b0609c22a6c7250e46104c2c591450da211ac85f4541866a208a270cb9f077a19f40b385a50bb6179c81e82f504ba00f449a85931882145c2bf445389ca114a258c5eb0ca111ce1a7811f0e4a177c36486cd0c1a1b1c328437f8bf6047a171d1751ee901b6036902285033f2c3a286508473059c38c42338c2211ca10ac7e9130d0816195823283ef1a0482b409f89c2173404f8bad18a60f320bbc37f040904b619c85f50aba1c6a036c06d0b1a410411840ff8d7a14f2071c10f00a229bc3978a72810f411c2f38f7f09ee0f9c19d8137069e0b8c0fb817680a31684006cf25021e12c4283800d0a82)) (q (ReplayFast.packedGroup 6 0x3d8c18e82d102de46441978401026e411c41f85c70bb607c48c087e1004211f47ad81cf04762224189879106b20d6c60b8c1b1b7507c6200883f0cce411c2e3831d05a2098c0b787bf01de0a0c3d68795111211f4010c25523220cbc30a857103e200822ebc115147117364f4867513cd17263388675171916ee2c889428b4315ec81a44fd8dfa06ec380416b841e05ac04c89ce89c313f427089b88b23202c0248f1e892728b407884928b130bbc14b45638482091c576451d8b4e1b1a284cde71d2a049465145079d1e3a4c1d68c9489f736840918de089f30cdc56244f58be6238a279ce751dc606f465442e585ca2af226ac7311701133e08d8e230145038622280e0825b13a40964319863229aa261c5690c0512fe25384b995321cc454e44af94de1ca45a844ad94a21ca452944a78e6e1cb454d431190ee21a429e41d38622074a252c3290e710756281830903a2075435a8c508947408c745858d0a79124e51680f513c5068627c84a30341119e20c8421021110562748ce887ef0bcc38142699f7e387c677419383262b52099c25d02de01740998251143504ce099825704a227aa099c4930e52095c12e825102a209a427285cb0e1a1c1c7df834b18a2140c3b586a9228a311485f841508320f245078995143213fc09984e30306281c361884d0ede045440787c307ee119a134c251092608dc386872902a23efc12e834b18a245142e085cb04ae1dac6228503064a283c508899514320264361809f05ea2ed44388775141a199c33b879509ce2814194826921f5126629487808927094412e8a16845337c474c81231b55028e0518ddc83db08a40f64487958e09045504485890a27d42e58a7288c30454520443388121942182c5c7097e0c1438d8bab073a2eba040d11f01020c4418280230b8e44da1c7c043038906661c782df05ba06621c7c38f05b602541be442d8abe159432843cd866a1c5c33387190b8e10b402e8b5716ce2d745a78b63082e13fc1e6880f08c223cc59b43cd89b21fc4401907909ba03bc4e987bf01260f32216c3350e2e199c38c850100ba171c2068fcb16ae2d745a78b4909b20de47858c330fea201c2168ba3086610544e980ef099a2404452400d801a21aa23ec00d1429117e006873e889700345814435801a2d02207c00d150510160068a5e880300344d343ff801a29b21f4c00d147d0eee0068a2a8733003454a438f801a2d921bec00d16510c3e00689fc85fb003453c42f9801a2a5a175c2ed0e0505f6125817d08fa44e415c83370656054a170c5eb22b505f6170834d066e074409b8f9b049644e40be86c51fe605e44a9855b17310b86447817c857307448aa8f3885630ffc22f42af890e0e3c24442ad8ab60ae2148c29105570d4462842919146417a12dc2ff06f909260338f5e846b1cb45324025804a4072114c229144e19bc51842298ce2242a0ebc1d70fda2d9a112cca922f63b8a10bcfa51179084e7c081da83db0bf454e41eb8dc23bfa0ebc24704862b6a0b3c4f7026e20fc823909d1202059a04ac00d0129066600680951619064e56985cb0b922b020b3c65b02cd05be006819281db09441748b9081b3090c12389fe8183251409f4051943602f453f400d8b42014400681d7018207ac2fc82350a0e07b45bf859107d213d40638a250332103c5168a271452288c05e83bb1122105c5ea8bd9103503060f581ed01b207b45da81eb03ae003427a8a2d13da28a4076899700860304512816f143907b60eb800d0b7507ae0eb800d0c4d075e02885d71e4a0cb41a5800d1776188a0cac445093106262c482c882ff124c2dc8701077e112a0b5c9af156103b627d80ec8233461485840d9845e3c92006c00d0b4101e66ba8d3508ba359a006c079157601e45da8f250016036408d800d16fe08bc41f80c70cce0bd449c811505a224dc69880e391a62842006c0791e4a0cb48858079176a3c9406c811b0016141c006877705ea286c5228a03039e0454168831d17e62fdc6dd876722fa2992006c0d900f200347928bb50016290417a8bb50236031c477811505c103667928079001a09d406c822f0086030206cc50700f23c944638183098612e419686bf13ca0bac5da800b0696003413a867301b21ddc88582370c0e13ec28381ef01c6046428e814e8233024c50d8a7f21a202f43ac875f1eb220ac47340d980f20034792832d04ea442c4f286bf05d619cc28388c7046e060c2618bb5001613ec47780d90d96126438040d981c6141c8ab809301b21d7c415850909aa2a6a087c6170d72224c38040c1a08e0cb45da834b22d20bac4f286bf03de45344bf9121032a071c031811880f316840bf80790bf2003427940b79ada1b6c6ba407982fe00347938079016e18b44958217107e2484333800b0236043c1688115126e030439a824514e22a1c2578619003e16140b5862504a237520b5cddf06c23742060c00d02fe2484005883f0cce24dc10b819904122a6453d84ad150a12bc3418619061e030405d825104610306355811505a20c740c488ff094e12942308811102a206440787a90e9e1edc43087bd080223e415686e902d60e6406041898d560c74412882710523d643d8880f0f521d34156883908ca1ef4374805f02d6030205bc0791e4e05fc006862d1256085c490800b0236045405b8a9914fa) (ReplayFast.packedGroup 6 0x9c42c18d0a88e720fc823833b0a1a111c21c89012325119601f837888c7244c0514455a34a32a221ac507002d08961128016880b18a46578ebb075a3b421cac123024a31aa1beca2d05ba0b6c5b3437990b6130c1c64353874615b41e785b8863f159443142f189e225ba173c395002d0b968b2816485a72ec407887b2853f10d4168837c8537034c680428585ce35ea139cfef002d09ae21690b684ab14ec00b423d9ffa005a11ac379002d08ce23284a908c507ee5da815882571f7c0aa41138f4e047a00bc0170225043e60983611a062e840668c60802f101400b812b133a08d4532900d14423c840778b9314b6051404983270b2a026452b89f305ca33bc0fd810f14c641341088409046507ee6778fbf0b160d2c194868704d60a7c14d81b506c20db482c8f22821f139434982f10cda125c8768705053a06dc2674017880a01740878a63002e29943948273144107ae6ec81ea821f005c510810f0ee6201c53281fb04aa27cc47b8a0b047a09ce36f8a6084ab0bc412b8175234108f6095899d064e1dd43ca85cb013208f20fdc12b133a199c3498254821f2ed41e44017802e10143b98807046a29940fd8a5d07ce296c24b876f0f6233bc7df8cd10d5228d434b8a0b05ea043a12ac4dd14b508d602e8404802f1014531801700ba299200bc01704671ca453041fb825626743b987ab0d9e28d45da8a63097a10143338671077a299200bc017080a08cc095899d01e207ec00b831f0ee61d343d58483080a19c416e8285025e33bc0b480770d521ba42cc825d05d2072a119ccd114c507ee00b84b314c9023e04783c2802f1dbc3d88405146a005c01e8234802f08cc51a82630256267418f82750ee61eac2028a6305a6113c00b825503f62db200bca63046628d420282750ee61eac241812b133a139413980f1097a23f433383bd16de140478f85910b76040c295801684e746445324233946a1dcc3d5812b133a08cc5318671097908ce11984050ee61eac1398a5b092e201452b4273946a04ac4ce8677097908ce095899d146a1dcc3d584bd0e1e08ca11accef058a2ed435483c90d2e282a119c7750fee04ac4ce8a5903b3026c886412b8226054420241138226291a08bc7d30d89044e08b86190225045e089873714c6187486e811701ca182208bd0dd02261cdc5318cd1146a18741a984950e8204fc16a8115022e046c2068dda822f4374089873714c6334451a903d0e820b5424b81d9048e18741a985f904e6097c08386791b29044e08b8a630e5a29842da8113177e2992089ca61022e298c4dd899d05be295c11a81d9141608fc86e8ec9208e27cc2e38317039e027408981da822f16d486e827314c200f453290dd046613ac66885030256146408b80711c450e3e281847283b30d4486e82c5071e298452c87370e62298c53281d912ee295c04f899c871f4374162835121ba27cc53083cb0c310db62f8843285d710242f887f883d70bac36a81ea85d73bf436d8f0485331c0445c870284df20fc01e80e50dda14f212ac1510cf107ee44583bc835b0e2485b84c116e1065e25d8dc082b7083c4de404389d23c6c38c867d0606171201ec70d04de00842748043007a1f7438b403d8e1a09bc0108043007a1bbc29e4097841e276404c8ac0807b1c3413780211d9240f404b815b208e20fc14c85250c82145c01e870282b70db40a9403d8b2600f204bc0430e1a09bc0108c4108f2054c386826f09ae0082021c70d071e008402185a50c7a0a640cb4043871e07ec386838f004218e48b485ef05d6025c0ad84f70676010c0d682992252163c12a42eb8e1a0e3c01084550bce176c29882ea88ab0e3c0fdd04703f61154328456b85da046a1c7c57d0c72179c2b58ec90bda2f8433e8b1b08f240f41c781528bdb17b419d832f02a517b62be85ed1d9240f48b0847902a606b486791928afb2e7c82381528ad7169431a8299108d07ee31b90470e1a07ec423802083f718dc823863f22d2054a0cbd16902b505e682390ab1e36056a08bc8050466140c66884eb078207ec038d0630d7a236c262856b0c76183431f819720561bf400b8fd1022e0714038907102f223620fdccd1023607ea2b5c6bd11b6122c244863b0c1a18fc820860b083e1bf400e856b038907ee2819063018e282c52c80bd1a6d04ae28b870d0c2e08cc2819063092a002c6688e23092e13ac18d8a3505aa0d0452b8a5b141608fc1ab87c90f961e4c2be848310f60f9c09589f3144203bc3fc887903f616c4179825921e109ce31187310c4618746688a3504e61254005811505aa0d4c08d8a65045e1d042fc824704be372a311c273092a3344281811b1c46298483184091416296406380bd1a6909ce402861701cb13ac1e0813719a2140c81e883f2106411c33e840d07a20f8426687bf01ca0414211811704e518663988a648c2f29943988a608c1301740a945f3871a34441c541978a0a01bc0cb80e9022d17ae4198569021611241df838c8b9340cc71a457183c20082291ca2d0b922e3c33b8b8a85fb11f405e82fc88030c3c11d847c87ff096c11640218042056218ec3c307050a0e00784f7208e2efc2ed8c1907861efc23384cc835b0cec8778bbf020a06b212ac1c1007201fa010c2f9012a00820f8cf49097900860b78523061e0fa41dd816f2322008404e83fe8043))) (q (q (ReplayFast.packedGroup 6 0x11c67408e6f075639ca231c2ff219511562f08f1a886f059c1738ca284ef09dc6d7442784e6095424b90b6881f199400e43ff91d607441ff43f59ac235a41d58d7687b734741e9cd090756343a1cec56d20ee14bc0e040899d7e3b541d68cb280b3022402c42a986fe18341b9426f808a0f7c7fc41e183c22d5211dceff07563b1a117c6af15e609045b342078a46091c32341e1846a2d3202cc3d3078500060ae857b00b216dc3c3903900023eca0cac1951c2506660cb8578832b066470a820718f60ebc707823b040e066470a8c7b00ae0ec470683af1c1e30040f083cf07b60e0c0908d890a2e06520f0c1991c2a081c63d83b11c1a40bc0f04207845e382c10381a71c0d081e0cc8e1507ea09bc1038dbe84df09bc02b81991c2a103c706903b21e6386470b82a90942232c288840907390aa62078e0d2076386402b83f508b6300424882a91c3611c421b840a8553066470a857705521b5c32a8426881f0fd40cc8e150756383c07383a119d909be1fa845b033238542bb822f1c161b4c37a86f91c36386432a840f04dd109e359885f2072004a207c1991c2a081e23b8e0f0756081c70643f58332385469d8e0f0756383401f840f07e90e76389839c881f066470a8d3b1c1e0eac706903b1c3215dc02b822f1c16103c42c878b103e109c70d86f5204d109e36b9068881f066470a8d3b1c1e0eac706803f00ae08bc7058c0105460aa470d86f5180e127c281891884df36fc00982a9213d08be0cc8e15045e38341d5826f1c1d08be1038dbf059a0664117806503850fd67e88dbe84df019c117823b8f1e36fa117c123219e36220ccc0570a2e06642d8816e8333059c63d81bf1c1606640b38c7b00ae08bc6c4803b035610447ba863b105a0bf469c422f8332015c24f81231b7e0fd4208863b0d5907c60a48cf083db001485b41e1824236220edc76d003d060e2e89185084d038e08a85d7017a281a06ac7050e0611cc3274079881e01e4526818301aa27e41958151134609bc54484e301c62a140f08a3b0dbe289c0f681f081c709bc0ed8a8881ab09bc544822f0476082403c8a4d081e05444d1816701c60352137c079149a0174207422f80f22934207822f00ba2a22117ca11081e076c1628a8483b7060c3948a86830701e4526840f0a0601740a8818300e22a244d18a3b1502138c0ed8a1111ee137c51341db80f229342078151134601745448abb13f2140c0c18a3b1f7e181c104823b068a038c3d7407983b62a1c03c8a85081e08bc534835f150210241628a75079a031c07182e71acd08be0ed8a8700f22a1401e8a89081e08bc4fc809d0b9e0b146688a1114760b54109422f80f22a1412c8079150a076c543840f058a33440388a11018e038c51d811b150208fc08a8d2e80f31874231807903b62a1c20782b70bf2440c51389f905b60a4450880e30f3229d203cc167048e18740ed8a8714d2115415b8a27062a45b44d1833b03b62a1c20784e919a201c4137822f079a046c540886f081a031c071807883b7076c39b8a8483b7076c3e6875f0945076e20782c514220b7c0ed872d13f23b2454444a3881e0b14508823f14ea059c5eb448f8c72401223cc2e71ad111ce32c869488c72a1422ac7311511105601f85f2880f00fc1c584e5096d0ece1d58ebc802f0ecc00b43b5876a005a1dbc3b7002d0ec61d8801686f70dec00b43af875e005a1d6c3ad002d0eae1d58016872f0e5c00b42858b36005a048c24b01210a0e1418ed684cf099c142438f84b20e3a202c5770b91100e1948588879b01c4251405980b21682156c63505590b8612c82e0872b157c431430b882a0252184c54101290ade81e8094852f0c5415b409186a202420fdcd3b231a089207fc55f0e450396008866081971744353407d827e01741e440718d7a2ed406581fb092a03fc836906706120a5c03888050616104c61b801701ca1a9438086fd09fa44840df8bd108520e5403e8c90872b031c028807d18b501c61ca81fb0a0a125414b84eb0a3233443ae8070872b07ec2828495052e13ac8ce4297976a054a0d8c4070956100a065c0cb012904e622a8e968197141435e8cd1092a032c0d881390a3106c635e84950196131407f906705fe0c1c8368505092a10342738c3720a20bcc1fb85a90e02448400e86931b1617041f882611b8a4262065d06705fe0c1c24a84c520da03fc5da86bd03620bcc1fb82972242032c0db84291aa906c617983f703620a5a1b7ca2d0fb22ada189c71910fa1c4a159c13f20b60f2214dc6b70a4d05fe2af8587231a3de48128501000a42dc0bf85eb0db10a0e6fc845d1dfd09c62b6820082cf01f400b41639a0a005a051c0a308c5056e733829b1929028e1ca80a2811f1fa40ad403989d22474286833b107e1bdc23980390b0e16cc1b781670b0e464c0828f6e8073411c41f86f702c611cc24e84e9123a1434047803900fe342c82385b30bde0dbc14141638c6a155a047c473107e1bdc24e808f0c86342c138408f8a2e11cc1c88017011e01f42838c8d06aa1014239883f0dee411c19d815109d2247428681630d460a241be865b02ce0f0c56b919282c71bdc2748685079a176c41a408f88e620fc37b849d208e0cec0a8850d09d211e425485db0b4e058c28e819b05ee107c32e865b091e0acc04783128953195c13844799d92) (ReplayFast.packedGroup 6 0x13e2d6841103020f942ad840d09ce00042b0855f056a1c9461b8223044e07048508040805300042b085ad1f7e30dc1288bf1009e070200cc1810b5a10440008561046e070400c802906963efc1b18c37009f0b8c23140298b5a10442ad855d0002158411b81c10abe16bc28b805f009e34b40148c3680bf104402dc40d09ce0184020404f846e34b4118822e80833fcc7b983f0803306042d780bb003200ae4648029846e00042ad85ad0b5e064c2318bf103ad00660c08019005202ec00082370b5a10442ad855d1e3600ac61b819308c62fc43178add0e5a2ada015c20b017608dc0c085610ab608c43178aa515f642443968af0805302ec00082370b5a10442ad855d0b5e0914121804108c6180c01440198a5206040008561046e070430585ad0822157c2ad80190b5a01041218245046e00aa020c24511dd00ae2ad855d1e3602ec00085ad0b5e118c014cbf1095a2da200cc5171db23b0c02d8e388003156c2d681bf0002037c00c802901a205bc28b8cb68053037c2d6839f037e15840158c81000218bc00c8029035206fc2ae854706e2078c3bc877d0192212c0ab851b0baa1484384870f191500ae00c80d10001006606f80191fb606fc2d6802b02de145c62f402b8052037c00c8fdb000215842ad855d0b5a00ac0b785171af235f469e83fb0c5e1c3c0f1877d109604b428d402981be16b400080191fb605bc28b855f037e00d40688d60803316b40b7801901be06fc2af80350052145c75540358a2e327a014c55b0abe037c00c80290a2e3b0a014c5ad0aba156c2af85610002037c00c80350a2e38848cd862f00520fec3bc877d01923d4c0ef823f08bd00d60d4839f1c9900662d6816f01f200641d680010ac238942ad81bf09ba0dc43be884b03c615740628eda803306fc00c8ca301be145c06f85ad0821006606f81a9037e16b400c804f191203e420840198faa1de401a80df000206fc2b0855b0b5a16bc295854702ae017c01b837102e2402c1c28cb704ea31642128105020e2b5c0208059093a128427580190a16098202fc1bf073e3202027c5ad0aba156c2b081bf0002013c02f80c903be2b9c1048c37190600040df855b0b5a30dc65f81e306e21df442580c582ae18bc062404f80be1444660803705ae0fea01ac001035206fc2b0855b0aba16b40b98035009e14446538c8b19820fec7f282d78ef203240ef8ae7041230dc662417398ce31946318c6d00be00dc1fd87790192077c5738209186e31ba027c04f0856037c00081bf0ac2156c2d68c7d194a09f40f18feb02e5013e2158035000206a40df85610b5a151c0ab83850faa1f6c064874b009e31e402f81df15ce082461b8c8282af0f142d6840d01bd03e628b80df800206a40df85610abe156c2d6805709ae0b5c2548157037e157c39e80df0a7e327206fc4a90e7a059c25481570ac206fc2af84d700ae00042ad855d195a32c46348c7107f6078c13e842b01be1dfc0b98765025a3d8c07c44a98ac206fc2af84d700ae00040d481bb0ab632a424f8e531dca0fec3bc80c921c63b9c4398f88893f3ad465483ad1d9511062988eb882af06a40ab81bf0ab6157c2b084d700ae00042d682d782ce32b43e882d6878f392c1d68e4e866312a475d42d7993a328464383c703be082461b41578b5e110439e855f0ab616b4294815707da46347b7887702de1b640f8415782ae06ec48841578a5614a42974001837606fc2af85af000239b46108e75191a15dc39e8dcd0242365c220853b0abe06ec0df80011cea39b42ae8c8d0aee1cf46e681211b2e156c29483ed029246347b780e519e20bbc4058156800306ec16b81bf0abe081c7ed800085af145c2934207893e39ca000c561037606540d481bf0abe156c2ae85ad0b5e151c73a8e871c823a0c6478e6f00560eb4739816f1e36353c3878fe30a2a2a7461180010daa3a14744894109023a2a0c9c46312a504b61e281a9037606fc2b0855b0b5a16bc20680570326077416b890502621de4064812d040e14ec2a083c7186e254c0be832b06620bda2a0c52b0a5246347b79025001e0f0c1c190ad118514ee29585291cea32341d68e710a5f46347b781f50705081e2d681bf0376064c0968905078a103429484eb09ca02c47b785770b5a0f14206855d0abe06fc29481bb120a02c47b784f70ac2015c0ee81310ef203240d4855b0b5e0f1c61b89530662118c3dd8206878f0f1c6508c87202232ba1e3c3ad0952438c72741938ac20f1420680570abe156c2ae85290a763c6c1e383c5081a08d42a0852f016a064c0f18577991a0eb4738419389d60f14206889d0326202c15982e70aaf059c650454190863dbc60c856e8a7739e46568531108603446b745319d9e0eb4656452f98aa0eb468644dd89ba32da293c5ad02dd148e29e82ab186d144671483ad1909141e7478c9507623a62254c3ad1da112661f68f55093221d41df902309520072282c5030a7a1c94376918289fb0eb46f244f79da632c41d68ebc89e321a4745872689bf17344e444dd875a3b6226bc0571e9e00dc64e44d58e6e1352267cf371a01131607980f5132d130e4f380f109832c9407989c883d73de40f58f6e84670b9c11944bd9d323a3c1d58e92896f204c32d86fe896709740b744ab85ba0a7a254c55b04a9128e1e7814a893f323c23bc3ad1cdd)) (q (ReplayFast.packedGroup 6 0x2448b7828d1f61011e08b8151008e0bdc0ac814b02ee000403680a3016e046a036c00d022e0cdc09b80a6808f06a403681590296045c0a88337008e2114125800d022e0cdc0a8816f0296056403681a909d6140428c804720560624118810922de43a40bb410982a20cdc86384671e72055415c4047801a14040e8829b0146431c0da824b03fa159c79c8231008e22bc08441b58b2e028c02381771fb604220c4c24f036a21148ba80a3031204220dac00d049e0d7c0e888eb046207fc874860e8353045c08d806d02b2052c19b813701460034053c2ab051a1d4a036c00d02b2052c125806d22de029c0d488e5052106a62d8840c80db01b40ac80a7925e0032036c151022e092c053815902960cdc0e890c703fa3ce48a781b5047a0624206815508ce01b20c4c00d0a1e431c1ff806d108a2254233848882b3003428b814b022e05440ac861305ee059c64a4159801a052c0ac86f5055505660bb800d0de20aaa056c00d092e0cdc0ac8049015a1e6a0becde11bca0eac6f8414b8496029c0e88f7506a208b2084c00d0a02052c0518ef5021105de12581c882e7145c0064117822e05be006833715550566006849702ed055600684eb026e0f445d24117826e07441a683371f3605f408b913882a30544006412b800216ca05bc35108dd025614e8f1503e502161738de6804316b4258401f8d3611ca006c15502e6062405b809502de056412e80210e1a0eec1f483990ce2185400f90570eda003408d816718ee0b8c04240b782561c3438381c108fa06a405b809502de056412e830f018e0bf41cc83bb039e0c945e586711aa607341f4834504c6360430381da839b0e640b7815904ba02541dd82dd05d2351a095c12b05f107060b7815904ba231c1f4809502b20eec168816f0352097406382fd05ea351a0d4c0b7080106260b7836b02b105ce0b787df02b104ae0ac817302a902de05b816f0256056206fc9031ccd02de0b780b702b209741959148816f0fa40b7802102b20254892820508fa0cac12e90d503121c1c1dd8321016e059c0aa80c705fa45bc3f18faf01de05a40d981cd172e09fa05bc15902de008489282050656097486a840b012a05641dd870d02de097406382fd0732059c3388d7318ba037c0df8659016d06960b380dc8327059c097418989560a7c16c844a8303054425940d19a5603446cb4173865a1c340a8857102dd0516788814481af059c05e81631792035a0abc4171309052e2108578825b03e40c485b281f3000479f40df9f9e1794328405b8e32016c27a840c81ab33c486740c5857a0352059c0010861021670282310606069c7b6406b825a232202fc2d505be2cfa02dc4e90471016621c883e809f42c440b404184c60a5a01ac3cf0092052c83b402b9d723bb41d58ece80533b0c77c83ab1db100661988cae8003158400c80570002157c2ad855d0b5a16bc2a3816f1e3600a40d281ab2082010427b84410efa212c387802b0c5e078c5c785d315ba1b8c2db890511f6021474e402b8aee39b2014c5af0b5a000400c855b0aba3c6c2b080570abe14a428180290a46016402d81bd0c16013c3bc80c9006a30dc39280c70056083421481df1ce1016e2d685230032000402d902510ee04e202dc5ad0a46140c2ad855d1e36006400085610abe16bc294804109ee11043bc870f019200d461b83730e4a031c02891830c26355a02cce451caa396438786e316d62e3c729824710ee38fc1e381bd190d013e0278e8f1d7239b475e862f03c60d5413c836e809f00dc09883f31f2239f40f18ef28083015c26b84f71f2210d201ac2091e36077c01a8e931d9e3b4c38786e3171e18bc73881bd0aad00d630588431ede1f3c43b800f000a092c82480b3187500ae17f8e2c803300042af855b0aba16b42d78411003200d4015804102ce0162020c411034a4104020804f00b6145c23b8e7280b7145c647404f9e36034428b80df00be32dc8cc86e30c5e2e3a020c51718be35841d68d68805716b4208855d003206ac01585171cc100ae00085ad082200640d580410dc600aa020c5171c8d00ae2d785ad0aba156c00c84111e3606f40d580350082390c0158d4480831c3c5c7862f008100d62d68411006a156c2af805a8083145c72040358b5a104401a852910860064020804f00b3145c644404f875a145c72840418b5a10442ad855f081a139c0358040806b00642d684110abe013c0d58034809f145c72640358822059c01a40198b5a10440c080290ab61574000855f0b5e14a428b8019018a013c02c902301bf325c0ab8e9080b3104478d86cf01f2037a027c0c50b5a14a400085af0032013c20885170a461034273855f0a5614b415186d117f6016464b8c2b1d2212040abc3ad1d2904b6028872d10ad037e2088f1b0972294a062c5ad0822145c0c080290ab6157478d85af018a463481286cf01be0a946fd8dff0e1e1b8c54e40df81be03e62538a3281bf2d1459c8731168503162d681810b5e006420880290ab615742af84110a2e3c6c20684e700be1b8c0b3919919462e245b582e70cfe1b3c159405f9d8a3b6c1d68cba8033013c2d684110a2e0604014855b0aba3c6c00c85af037a353c02f88c911de1ca4028405f8002145c2d781bd1cd206042b0855d06a2118c1168c2502a6184c02f80631721017e86790b12325) (ReplayFast.packedGroup 6 0x9b60da836706fe07040a880d5017205cc1368065038615b4180426d80fe00fc136437f80ce338403984ec86cf02e40b981b50382097412881bd06ce05442398d3b06010d9e0a881b5037a070406a8d3b02f702e40b981c102f6218c1364301820e09b61c584bd024605f205cc1b518fe05440b981b50382174408d80b9068e0fe413682550dee23a40da83f902360d1c13681510382174405c8367060244740b98255086a1bdc830820b00ae1804055883703390c061fc81b502360d1c0b9825d22460c0472f85b104a90d9e1fc81b502360d1c0a8817306fe097489183670602060c72f834d07da095426383bf0a861694207437f87f206d408d8173223a06d42e8815103060e3c10586890f1e1bdc1bf43f9836a17440e0907708090b0e7e381db07f20b0c2a244738382218c61b81da88cb1194260446f9b5618c46cb446584ea03d4261444b85ce059c0b98ca0884f150c1644349849a1e142e3834917d21c42202c1c10ada071c2e8811b058220cc37f43eb992a3a4c1d78e9887ab0f546d540e18ada0384468833304ce12721eac44b1b490ae612e82b887030f547e5426d8e2a046c1368e5e85a7138c169430d875e37c217fcad1159e1cb455942b388ba328211dc86d0c9d085e17f806c81ff088c1214035806a03fa0f6c01d039a07b421383eb060e0c3410b41ed8d821a62057c005001e411c2fc80ae833b059c65b8173195903f67b890230a5207b2048cda50aea0eac6d08da91b06363c6cb903b037206bc6d78d9b00ae1b942a58fc1080a1e1c3bd8f91005e33541c0862b1b5900ce0198411006605cc11d8edc80670244232803f033a3b7403f8f7500c601946bf8eeb0916380473190f301fa0acc0dc81b31d1238ec3dc8787019e1dec69183fb07be00cc46a81491b6d0ace7758ea5024636dc0bb8d8b0dfe0acc782419d82e63b54048803f08de3e34431817308ca40ec77b857501fa151c01f8f751aea3f4403f86e10c5606746fb80651d42101472d446f82e6024401f8465088a36c47ba846f0aea35d40ce8ea102463f446fb419da0763bdc370854b0372069c73f8e5b0c620672237c1731da90246232840702e6024476a42b38dc203f415981790e1e0b9c5c444659de205cc77f445f8296093a22ac67d02f1114e2c1855b0166425220ac4151ced112e1d78c6880bf017c5ac82d91661108621089cc888333c446141e7845e079a1ddc3bb0c5e18a478044398e5229ca219c1c503960bb40f344318b0604aa209c29b054e104a213c6f70c09103e37b85ab081d108608a89a4871b10b41c643d7844a0f5c139438b871636aa20ace71075639b21d9ceef07663b4a208ced51de20eac75f440b9c9e0eac72544099d02323c1d78e72880f32f477f83af1db90ffe214825f08e10fce1f98e94874b379c6f183ab1bf10e2e6d283ab1b410afe15f83ff027e073c1c4cf9d03110dae1af80eb07ad0d7e3a2838911960e2c29483a504e50afe1ff835f039e0dac24f805b037e06dc0de8e9700ae10040c484bb029a055447680a111aa018c81888a900fe0a740558009057e0d8c195808f1a2910060e7840086d7073c1b58273119610060d488f086d703ac3a2435f87920534197840106be1a441b585d111851006005849f00b6235417181bd02850ffe1738eca8167063c14880b287e73a8c1d58e9084ef469c0b840ab815609da1e5c6e70aa20f2a05dc0bb02850fa66d38da3075636ca1f2c1cf03110f366f381231b4d0f2e3158404874f158c57b823f074d0f1e25f83c1895a2952143c1cf025603e4143436d88320db204bc097136e19d404743bd8aaa10121ddce850c423a0a1d3cb5d046a29ba02dceb51d960eac771400d80b600321cfc50500190e66291800c8227044c006438f893200321bfc42700190de620a800c86eb468c006419983320032154c2a900190dc622a800c86df101c006436d9c6200321b5c46500190d7e1bc800c807300e4006434d9eaa00321a2ce2b00190cc6229800c865b3d1c006432586fe00320bfc17f00190c461b6800c80fb01f4006430f871e0032175c2eb0019065e0cb800c835b06b400642fd86ea0032021c04300190be6188800c85af220c00642d1879a00320eac1d500190b164bb800c857310cc006426984d20032155c99100190a46148800c854f0aac006429f8796003214dc53d00190a5e427800c851b23cc006427f9556003213cc7410019098648d800c849f0f040064215842a0032121d05f001908e6162800c84632014006422f99a20032116ccef0019089e1d3800c8423208c006405580aa0032106cf1f0019082e1de800c840b464c00641ff96e2003208fc11f001907f65cf800c83e73b2400641e3a09a003202ec05d0019076e7df800c839f140400641cd892200320e0c497001906d624a800c83531394006418f8a0600320c6c4090019062628c800c82ef1454006416f8a2600320acc50f00190556275800c829b13a4006414b89ce003208bc2a710cd0426286800c81d7084400640b386a202ca053c00d09ce160c8908f0d0c350286334800c81230ebc659406d98a20032023c00d058a0034023818d066e04dc3a980eb00da464c82f800d0a060532036c00d00da04dc19b875306a2140c5558047031e092c0c681d10f060a3405082b91f6101b60068137066e1d4c2818047031a)))) (q (q (q (ReplayFast.packedGroup 6 0x9ca0dac1cf0791061633a8671170505ee46482df10ad05b616c8a32827704ec54741658472031a0abc18f071104961a08184824326ac3618a00822f294c11f8a18821b299c05e8a0c81f7052c1f740e19dde3b4c1d78cb08173073c15740a7831a0aec02a4089897a1b8c1d9406f80120aaa024c05d02a50116004845e8067106c32c8330802715cc2ce8fd9002500260da82f9001100460dc80670475002600886fb006605cc12a806f0716002437c83b30dea1b4c75b84110caa10ac13281b300ad00260b9801100661bec12a80490aea1be41d9854b00121874369859d1076032402281a70815011600886fb02e61bd420881b50089012600886fb0df200cc0b983b30a960954004861d0dea06d436984110ae6167441d80c9034e393c022c0130ad605f2019c1c100221bec0b9800900a600f40da804500923e34324808910d205cc00886fb006602b2044c0e1023500ce0b980110df61bd401981b5079211742ab405383720c7c328404582e6004437d81b50382011407e83d4808b002401e817300221bd437d81b503820f2402980fd006602b409082b28013004413c81b505f20224022817300221bec12a81c11f1a01243b88381036a0424004817300221bec12a804907aa07042b686f90dea08b40538f7d00d902b60b28c708013002427c87551e1d0116044817300221bec0da81c1063e0f2402282ed05ea05f408a80b8814f124c232873109c1022604482d1014e004437a86fb02e61be40e0806f05e606cc5168057015a0e6443140ad876609f41c540a78022011417682f5036a004437d83c902e602b2044c0110df605cc0ce80890c56059c6554089836a0b440b980110792067437c816708962e1c3878cb080df00440e082f30751011600881b505da33ca008c173002201142d880890de2000405980a705350116008804505a20952022c011036a34ec037804502f901ce079838a80df06d469d81b50022022403981c1097a048c1c583a9056e03ec03281f1027e0d341f68115077201e4086822f00de030a086c115097a048c08686d30c3a109c2eb8a4505ce13fc38384db1d523b3461c8e4f077a05b207dc011097a048c867838a818711845464089836a0be4008805302e602246f0801100a605cc06180891bb603ec1c786f100e607040d582c91bee045c6e340fb871e0d540de8dcc811301cc0da817b011203ec09f81c1022a01e40ab822f133103ee0da81c101f601e2044c1b5038201e407d80c302e607040da8073027e01e437b883f02f61bc40298011024a0c6453984db0111049600886f1036a01cc09f81c100f2045437b883f09b2022452287310b622902044c4170b320b2416381c7085e20243f581ab086a0224092845d0769071e0778123040a3da421a417b81861bc437b859900a601cc0da81c102f620fc09f894500f2292452a82c7082e08d426c81c710120f9c217869d143d071e3f58167076d05ee06186f10dee014c03981c1038e251403c899b058e03cc196817b14a9071e03981b5027d05ee03c899b1492105c26d8b93046a20f2061c01102e6014c03981b5027e05f40bd82e7018505ee0e0807902e600440da8ea901f708d41178318818708bc2eb40b9948201be061894480a706d4117811a808b08bc6794011838205cc00888cb0f8a085a008c073036a04fc029803d008a05bc084817302f602e40e0806f10c640ec01f8f7500fe3f442968565085a0bac12980110846192411b8607045e13341dc81c705ce13fc0488115128a27bc50380e3068603ea0e3c5d71bea29fc3878df2812337a46f58d330e1e0142037c053008a05cc03780910c9101be029803d008a07042b6806f0be2123c0e5406f808a07042b681c700a605cc022865100e606d409f80b9043e163c1178f6700de0d9a0b2c30d1bc904a622585d68123014c022816f021205ec0da81c107021594048853506d20f8a048c5dd096e0592029c045038215b4039805310c640ec88186ff0d52024414e918301de07044318565007e01dc0b981b5027e01fc7e88065127a02b423081290ece203c1198a7a815b02b44a2811501871cc452240ad9be218ac6f94091808a070402988630aca02e401f856d015a3f4404840ad8382014c1d4856d02e6015c81d8a2d015702ac74f409182e601fc0828301038608dc114862b012225646f9405380a6099c1fc817300e607040938e2f020e2b5c08280c30ade097c0ea80ac84cf05cc0e0856d036a099c14e81270ba220ca133c26700a601140b7810902f607042b680491b1645fc37f84cd22b20e7a029c07300a6054c133c0b902e606d40e0856d00e60ccc1fc813f04ce0d9e0b3844b0bae31c2029c0b902e601141f581c100e606d41b38049020e3e340298047033a04fc20282db145a1cc42258b20880b112c5ab8b5b0b962aca1b3c173042f0fe40934045838241d483b80450de201cc0a9821704090c06032806f024d05ee039912a817306d40e080fc80e70c04039817b017205cc0da81c10302049c678886d03b50c060bd817306ce0c0412a438f9bc213f46384367838215b40bd80b902e6049c6c5815104db041c7ef83291f8901ce0bd80b902e607040a8830100e6049c12a81071b1615b48d0407382f60c040da8073039105ee0da81c106ce054406a837f04da11640db817a84db09b4180c6f10459) (ReplayFast.packedGroup 6 0x3f453780a7045a05441a588d5022e0614195911d06c606cc1778653180e03ac1fe810708dd061600a80fd14de029c300817b048a39dc3158e7882f703f45378acb0e522b2208bc18f00e20b5c08b401582c6028407e80a7036e06ac0a888d5030a180400a8acb045a021c432817b05421bac038831919250616195828e82f729bc1228001010e02cc55d848682c703f453780a702ce32340ab862f0c5232b41568cae82af32343188caa81a30344634413584ba0bbc2fe825d06520d8c1838459026a06dc7ff801a821b0afc01c40fd8142097405381db02a2184407e860b10e60884058856e81fb00e411c80fd00fa0b9c063810d1acd03f636f815103b6097434080eb085a000408383fd0715028607e80a102ce055c11c818f014e05940358c5d037e06f46ab80011a9a0d5415484d3165d055e05380fd0142059c09e8239031e0e24063806b10ee0a6c62e86110c1504f609581670472063c1c4902f0072031c0358d6718ba0b9c1bc813e8257095411c874300d604966b68d5f0756359a08bc0091196016c165824907ee113437e40fd8012029c0ab40bb817618bc3188e028177374c3158dd0814329bc26a84af16a5025e23388ba812b0f3c26684a320a9021e07c8431053501ce2c3812a807b137c35085c3138d00e6043803904ba025401e86d300aa076c116805d093a1a0443b842d0dbe00040398605030a0eca039c0550072097404a8087007a1b4c24e81db0d0210b4116887702a21b7c0008107163e01cc4df408780721b7c5128039045a1aa402a80eb02a20a5c03e803d05ba021c02f81a11341021e0c7825d00aa0aa41748001085a12f202fc5d714ed00e6525815300722efc0434039812a00f4369805502a600e411c80c700d6025c050800b093a0a5c5ca830f04b20e3408d805f0bae376c08b81bf02f902860a98097066e015401e86d3007208e403580c701d6098404381e11abd021e043803c812f054c01e803904721b4c03582ff010e2d6c5a6875115d5021e3968a7e807320fc02a8137012a00f43698087042a0a5c01c811b001612742eb844302f9025601e8095039e07fc02a80eb06be06240aa82fd0da6025c05080fd038102863698067189e07aa04bc1cf03123e740aa80eb032e0664050805b093e3f4481888a9037e06dc46a902b053a3ba468a911d012d025602a8125231a04f4118849f037e06f40db81ab00023a5c1718d6b012a054446a80ba812b00f416e82df0da6017c584817b012a420429c8659114104f609e805502ad04f609281db00aa157c31a812f035904960c780c580aa06240ff81a903820d7c69d805a807b015453e803d027a01c4062918d10d2006c0a940c594fa00f409e8071038616c4004805504e6072c0d48187070e054c12e82f5018903f602a8f79073640942204045801201540b1403d94fa002401e8055024a05540c481b514fa002402a845b031a29f407e845b00aa00240928155008a061c2d883d6830f0154004819706de23d470e8187038e0e32022c055008903f622d81c301fa16c40e5c055001209cc01f826b1066071e0dc87048387002402a818d83f6058e2d8805a824b04940a9412f8352093a092c1511341045e62e8d5f075a359a053c05508190216042820f0132278204ec071027d02161078aca80271b6c009406d809a018c6f180851bce2ee46fc405584720634063805502aa027411b80a7024a359419b812f009e019c0328063022e00242d8806d074607540e1800b05da34dc08585d6822f02740928d6503e6045c0b1823f0e5a286a0b1c18d025e01540aa809d024a359419b804f00ca019c0538237018e292c50481731ad2350c173863b001607541fa412f814e071a092c15100a9029e02a8151014e02746b281f300d5029e04e805502a2072c42b823f141d027602a8151018e029c04e8857024a042c5294125813a215c0538167018e036c3ac8f5902c628cc16c81731ab2353c0dc8c5e813b029c0c6816700aa049408680bd039605ec04e806b03e60b144f5833f169502760aa87cd0f961d7c24180dd025e024c04e80ef1c6627aa0e5c00900e20b44117807d0236038c0424125814e059c06d87590ebe3d643e681cb03e2058c52182d504320494500831b03e62a720b1c18f0d9e0dcc03e860702c507c60b380db0ebe1f3402a80c705be1cb40f884d11696280c0b9867a83e314940b98d4e8397031c085c00900e20b4423c807c814f283c5258343031a299c0b38055014e072c4fb8317013a03743af87cd06ae042c01e817a8397063402a81671496283c53380a703e60cdc08587cd0f961d7c24180dd0126081407781cb14720b5409741cb845e05ec0c9410b949629fc18d8125021601aa053c0db0ebe1f3405389f703e629fc18d872d024a29f4085c22f1471029e18b8751024a29fc0438a3880db00242d883f480ab054c053806d03e6015402840a581ca3d9405c405580aa05cc0a9825d031a059c0638fe30162076c116863b0c6e18443068221047a042c8cc405582a6063412e88d500aa0cac0ed90d50c6e0292053c0a703b501b60e580c700d9075646581d3839a10020e5c18d11aa071e0b380c702e6317a036c18d00aa071c31f863704020e8c12d863b031e01b40a9832b040605dc0b981d307ea11ec7454055831a0aec02a81c783b6054a0e0c22506d6)) (q (ReplayFast.packedGroup 6 0x170400f80a4819b1b3c309810102a50326477873710ad026e05f80010d9e1b8c37386d305b20b74064822d00ba076c04d820901ae30dc7ab80cd08ea021c1d9886301c1035e116834b03b6017436781cf010e103461b814b1eae3bf4626854c8137026c3948a2d11ee2b9204dc09b160d03361048c37018e3d5c3a38d7c81930b6416f80010d9e28ca05fc0010d9e1b4c05f86130b7e015407582390dc61b74373806b018e35b46ba88a91ae502fe36782cd04ba0d9416c82dd1439026e47b8ae88003000404d80bf00ba0b64057c0af148102fe16f816d0137032404d834f017e0b140a940c98002026c1a783090da60f1a05fc0010da60b7c16e837d0e522c4204dc00100ba0b7401b83c901361ca40c78373178a054402e8607135a44740998a030132035c53f409b82a201745e28a9b1352447447b813309c627fc477873a806f28b43948a3080030b3402a8037031e000412e81db06ca0b6416e860d052e287415486c9085a147401840018dce1b8c369800105be05b2000c185031e0a5c00080c5006242bc76f4001831e000415440378dba08b416f82d9031e1c7c08f8611030a2cd408d9023128a37b2017c02f006200dc07c822c806f00bc1168031037a00bc0a88001036e1bac10580370232026c30081e513fe0eec05981bd0e8643a40a1409b806200bc0a88037023200040a5818f058500de55d802f98fe00c400081bf013604fc01881ab036e06fc0de811b005e379c6f18dcf1b8637241cb80370ab237bc05f87870ef60fec80581311bf633640ee83e122c102fe0ef8709041233aa017c13f128a00bc0ca8e691ce639bc720855905b600dc13b409b845e04b2044cde718e60eb46f14083894610f2030c273044e0f2402a8061081901b646f8ae302f20f3c036406184e6056411e83cf0296011422d80610dfa01b632d8569099a11241b4406188b609cc203823d07ba06740308283023e046a030c6db0c5610dc5c2403b807601840b38cb480c300ec09f827300620f7c1ee819d00c20b9c6518d0f01a603342048d69018e2d1c84640618c5629ea026c14b012901166248c3d075e2ea201dc031001212742218153107e0f1a018c04502e6003e11e8029027e000c11b83c9065e43fc679800b001e0fa41d2812308420fcc07882ef145100a6022823d18fe003c02a83e9074a00a4091811507e60ba417a835d06b208440844029808a08f463f83a5001e0fa4001823700aa054c0178029078e0cec146402f822a28cc12380c2805308f436982ed07e61c0c09183a500da0b04276400f8006003c11e90cf00c20fd40a480cf07b5003e11e90cf01ca054c2528003808a022404d823d027a04fc08e81af047a433c032903103720fcc082800f000638d430f83ab1ca1003e6f383ab1bc5000e064883b047a06e41f99031020a433c007803b00aa000c1e981f90052152401785750dce41aa017c23d219e019475583cb1ca1000e3c6823d219e01841fa8065009a020c0178eab1ca200c40af8111000500be04187890eae1e1c3bd83ab05ce38842a7802f1fa6077405f820907fd041611e90cf00c20fd4032804d1c6e3b5c7608df91cba05742ac803703161e1c3c68f510ef604c40b881dd04ea04142128385078a458408883db0106000a08ec09b047a02240dc81af03460fcc08e8c7f02f9047611e8ed71c6e3b046d98e5d0992048c3bc8df901923f4442c82a3023904f604d823d011206e41f9813d18fe05f46fc81231b6505f60be83ab079905f66f181231b4504f604d823d011240c486781b907e6095c0d1815106b604640728cf107b63f2449e83c902c637e4373806c81db19640f1409b82e60112044c04502e611c2022c05b0012127412a80450112026c0a9818d0279022602d8045001203b404483c7031e0dcc1a7829f12fe054a044c0ed008a016c004849d04aa31fc88e82e902fa458425e815100b2048c4db838b088e0222076c05b00120954679817d018604ec39b80c100fa002408a805d021101660c38d0c808b01f402d825518fe05f40228009093a045402c84bf02120f040a881db045a162c88e86c90232147c17180ed21290426061813b015f1ca4522405980b609540848009093a016402485370f7d01662fc90b1015e04641ec813700b1045e08c811384b20c42022c055030a044c85880611ace026c0228153177e08e403541138136011402a805b093a045c20e8113008a015430982f70979045e0a9809b80aa045c0c2825d057a31fc0be809b062219140a881191a1a0c940b1c11513de02644cc409b822e015463f817d030a026c0a888d48137045402a825d0ca2054402e81631a1a0aec88e809b1331045e0c2805500160f2408b88d503e620346864185830a01f20c6c1f3107e0cec8b082f0830f345c1d58d06830b0b9c01c417b85be221209cc56d1b1609b208bc13f23220f2200dc055003503f60b9850681433a2c43b83e4802b028400a836101fa002408b40fd822e028405380fd002a06f409c82a10459058e07e80a1055a076a07ec0a702c603f40048ee281fb029c0b1800901fa29bc3158ee501fa058c00480a1002a0d843828fad03b5058e00a80a104ae028400a816301fa29bc0c080a70c0202d40bd80991a2e18ac68c4163814200540c080fd14de277c39489e0822f03f4537843914e1005600a81630142) (ReplayFast.packedGroup 6 0x132c01580b9217e19ac149828b078500ae02a907f011a2404145401b80360154015403b8036109402a8043005708c4086401b8026109402a801b008607ea00dc01b000e169c01a842500aa3de43059025108633c40588127037615ba00dc013000e00d402a8f7900360fb404b9185031e07cc2d3814b0b5a01540ff80a103d9006e00385ad018a17743f74013831e001c212874522ee006c2d6801303fe245c021401b80aa0efc2ee80fa802700d40a94007806a109401d8007119600fc7c682b902a5001e01a84250076035402a861d000e0e2c6d08dab1b52313c820878f06f636c46c780131b05001e0c78035007601ac46a842500aa03d4031802b029a0aac021803d0c16019c00d853300fe44ac003831c807b015402c85bf011d00ae03580f3006a018c4c9803d00762354212801d00aa3764246860b0056016400a85cf0109018e01e8035007601ac46a842501aa00740f982e10c0a40b40ba840302a500f603580f301ea00d401d88d5084a035400e805500c609640f985d907fa00f411a8ebc80c7109402a806b006a00ec46a80d505f6023c185813500c501ae01d806b0c16313c2c6829a80d7015401a803b022e0fb42f4834d0b7a014c018401b8742006a031c01d010a26dc396816a80a7245c0a9403b806a00ec00d81528077014c01a842500760e04031403b80761094035818f008605bc2b680551f1a18e47e58005010246b4172406b806a018e01680948077063c02a803a80a7063c01a842500aa089412a816f008611a402984cb2082018c11090bf000a07d4089918507da18e40e481c502a60bbc3584063831e015412a8225084a010c23a871e80a70954112805318860e0a029c383174e0ec46194035884a00d4027c18f00aa0aac10a8042806b109400fc18f20c6031c02a8155031201d40b38151003a01ac01a8c5d0666007c027806500c6350469a80531aae0a940008a4280a7007402a8053037e04aa008c1bf0021014e0df8052815705a4055405b8b32016a074c14d0625039e02a828081c305542c0402180aa008206cc0550c89035e0e684ee808f002402340cd801a03b2059c2390165031631a8452817f00340f14039807229ea05cc0550c99025e0a58f0c812b0154328408b80aa193a044c14d113d020e0e6836c80eb063c36782a90b5a03141a784f10062010c02a842d04ba00a40a9401d831e00240ff801c80e30024380406980121c0a030c14b07e1009e182802680970034134403580aa184c17b8d568053063c09b8029039a21fc0c2800902a2015411c8297018e01ac6b34029831e055402a8188803b063c02a82d70039003617a822f00ea08b40c7804b001a2dfc1e480350d1e0b5c02a840d035208bc00481510dd63a2c014808b079e10ec4298abb099a058c5fe404b801a00d4349800902a210640e980b901ca028a01ac071031e003400487010e0a0b5c5bf822f07923a2c02580a30a120b9c2eb8bfd006a0222025c18f001a002438087050b0a0b5c02a81bd00d20252006c151009600342d8806101aa33c409c822f1eca00242d4807107923d7c284808905ce017a030c06100f708bc03ac07102350186025800901460e542d4807101290036025820b0dd600242bf818f041619f4037832f029a0032026c2cb0061012e00487030e0a08bc038811b1d1600c46c585530145011e00787048087002424e401d80e200740e1403b83fe070200ec00f00121d1407b8704801f002403d82d1001e09cc02d812f0012117c465400f803a054c007800905a201ec0268361014e08f41ef8fe2803b0544168807b009a015405381590075003e168807b009a003c00e82f30086079c1214043801208f4023804b01fe071200ec00905a201ec026823d04de003c17a82f305da029c1ee8075003a010c1ee82f305ea1bbc0bc833d0bee0a42021c009047a029c1ee83cf04de1bf42b480430bf20184138404380960cf40c884330085007618182f305ea0b4403d821d0496088c19e87a5220611540bc82cf003901d600480450106086c03a408380123ed43f091710df901d6004823d04de01540418597086601d41ee88df21de180203ac0090812079403a80d9156d020e8a78f3900950136171807b05a2003c0dc82f505e6069c0d98463019a43cc8668153010600fc03f8063001204dc0aa814f02b2362c04b86fd009a029a041c3df22c1003e063805505a201ec004800f047a011405383df02b23f8c1b0825f02a60bcc041916e801f0154168807b036606e417a840d00aa0024038800f21e602fc1ef81e5085227fc740862b1d050336168807b00e200c205fc3dd11b900ee038803a80f701c417682f5037e1bcc004813f231a059c08d807a812b09240174069a096444c0a88055001210341ee817f03fa01a40db803f072a02541008fd103a60f240f2822f13fe18bc68f81631bf501a602a911302ee056401a840d07ba07f41e784cd209605dc0ac91130012355405180e900d20d4c20c847f08b20a62034c06917f102560ac81bf029600fc1ca8fd103a60f242cf88cf18460252052c419039a059c14281d3050e32d204dc02305c9007e0c780e707421c7a000c0bf0da6021c3738001017e026c07581cd035231242fd801f079e103200fc00101361b740e686e71dfe1b8c77e81a9189217ec20c86cf0da61144066815103b6))) (q (q (ReplayFast.packedGroup 6 0x42da005c009000a001c00581d318fe054400b805d045a01f404380bf180e0134057841b087e045405c80bb0072012c01185df11ee00da00bc00b03a631fc00382e906fe389c03281ab00fe00fc018400b800e0544003805d000a00040028079001a002c06a80170e5226b200bc07900ee001c07988ad03260c9c19187691462280c3b082ef0282024c2fe400d800a01dc011803d064e005a005c009000a035403c800704ea0b7407a86750c0a367c0df82e91b720a14011844f0075001e002800900160064443899b001a3f2450f82dd005e0a14003833b051a021c17b80c10236377a00cc0090159002e00287370012001416f800d110e008c0568fc9208e20fc19d82c5051a09fc01585c70cce0cfc01d8085006a0c5400d835704c603bc3e387c90f7e1ec43c98093096a2224005801d0051003600480ad001a054c1c88019003e29240178009000a0cd413f80790166031c0438285046a358a00fc005001a1cdc0a9839100320cd413f8079003e01ac0638235014e357a00cc01902a5006e002833b0e6e0b14146827f00760cfc042804080330024006883f208e427414480691136015c00d400d803200b42fc833b04fe0084162802f13e2091415a8857001a353a016c019110e266a00cc0050e6e221c011800505be17e419d82c5208e09fc19f85c70e6e00a401a8b4b04261f2c04984830f7e03bc0c94017800222b200ac1731d45004e0ad8ff311f50046002800902ce32a48a18cb10daa1b8465980971955003e0048c8d02ae18a403980a1003100263698005808a116c0048005001e13fc11681db0d52181c043816705ce3a2c0188377002e1f947ac880f0561003e0028a7c801300240a9400d867609fc2fc802102e63532004c15100120014022845b001a02b4016883f0676411c162824704fe0a3415a813b023605ec6978d3100ce23043df400d800a23240568351058900265298005800a0034004804508b6029c008801300de023c1af849f00b6005403b84f31d6a08d40544005801a0014009800f018e08bc004804508b601ec085805f1a6d004e022845b00220a4415382430b5e011c0b08030801f014442b873100d5001600780090296093c0069103225600143458abf06e2011c03883d10b0a0162002c00d0012052c895804508b6093c0368013008a116c008800d0012052c895824f00da00c42fc8004808b0114006809c808b01241e48063005a29f40a88075008a077454e89ab024202640528774808b05444d58a9d0d9e011403a80bd1432280412681d1016e0cac2b3809302ce0512022c32709c601d42d187fd002a024c500816701b61d643ad8f590ec22ec4853822d03b6021c3038a2f00f206c41a480eb039a10641c9809b008901d612082450c5e280450c832b11ee054451789ab153a29f419080b701861f4c00a4063815a012602e813f005a031403180890672178c2fa801d04fe1fbc03a88c904fe4484063832d010203840244081814e0492031c0c5029a023404f90470676022c031827f01020a6c46480c7004211ac6a7409f94fa29c4500809f135503162fc86cf011a059c5298a0102f6290c10c87cd0ebe036c06e88c9013209fc19d89aa808b05dc45d819f118a0112061c59518a60762052c75f0349001e00380a48173063c24d406d831e01b2057c007015d00de00380368167001c06440ad800e0f1a039c00700e502ae00380c28153001c1d340a1800e10c2037c18f00dd021e00380868137001c8ac4025800e063c0124097800e03e204ac18f0bd5009e00380268123001c61b408f831e0b5a025c0070095023600381d68117001c4bf4085800e1aea040c18f052901d600380a880d7001c4774069800e2172033c00722cd018e003865680b3063c4094057831e066a02ac18f08ad014e0c790be809f001c300403d800e2a6a01dc007148100d60038a16805f001c528402d800e2a62015c007145900a600389fe8047001c4d44021800e097a00fc00714dd00760c78339083207340a6814701ae14d41158d0a8027001c69d802e800b4634009801b000a0a9c003842904be081a002c007031e052c2af907722ee02cc1b480050852097c88f827b1ce9006e00384128027001c07c85af0b0a08bc00782910852097c1ce82068023003c8c68e8b00d1001e00d80110026001c06c81f68023063c00f8055030a0f2400e8c7f00220b8c83180751ace038c6f2401d831e006c00f83c9030a001c0ff805520c608b403a8fbb02ca0a5c066811b0252024431a80ac800f006c0a8800711aa01540b3801d030a0a5c650401d8036054400380b5002600840fb40078026015400380eb030a05942b780111ce234340678d668023004c02a801106fd001e0b2801b0026039c00f815100aa15bc06a8135000e022c1d0841500b2033c0924007803a007c302801b02a20154009856f01aa001c0db81bf00ae037c05580011645007e02e801b82a6006c014801e803700a40274013800e09740a9802900f1001e01a802d0076004c00385a70b5a00d400d816f004600ac1df80528057063c02a83450b8e026a011c18f003605bc01d8007005600f42e380c500461334235829a807b063c015801b02de00ec00980070b5a00d4212801d00aa24440b384cd08da107c0748015046a327406a81bf11aa13ec267402b831e006c0b78055098e) (ReplayFast.packedGroup 4 0x14003800b02a2000c06880f300290036006911d000d00360038003001a0d8400d8167003b00140008c948037001400cc00302e600040b38c96801b001c1748005000e0544001801902e6006c8c280010019006e002800102b500660028007001605440018d550146000436781831a06034c64b401580461ca402e89ac8027001c0a884c4801b000c009400b80120014005800d01ca041c0018007002a032c00c805d03b601f40b3808710da02bc0188115088a31ca00cc0050012002c00681070006001c0b380010032111c1748c9b0dc2021c64c4019800a00040b3800303d2001a00ac6cf0029005e000810e802b002c0068107039a03940038f6506ea08840ed400d82a2001a005c00702a20034004800b00861114043800705de0052006c00900160734003800d0272021c00ac0050006000407e400d85de001a005c00502ce000c003800105de325a001c005000e00341a3800b037a068c0d781b904ae09440c0823700ee017411681db0d9e1b341658c7f000617fc47087a3007e02540f780370206000400a802305a600f200ac005050a005474f400d800e002c128804b045a00140e98079000e002c0c08257023209440de805d03b6003414280170032013c24282bb1a49006604d879d00c1005e0e980070016076c128803f0122)) (q (ReplayFast.packedGroup 3 0x3ac03e816700ba08b404380af019a045400f400f80f2001c005800302ce004c63440018002001c006800b0006046c0e6807902ce31a4009801c8003001400780011d2d003e008800f000e00340018361108a15ba008c00b0006230a007c01500f206a41278007002a01e40a8801b016a003446b8003039a059c0088257001e02ac6384015800e002c0a8801b01623fcc00688d7000600541b08126803f001463a86e118ed006e002814b049e007c03c801b008600040a5824f000e002c001822d08ea0fac1ea801385de004a00fc0090036001c006800b0006059c075822d019a02fc013865f00a9006e0048086802b) (ReplayFast.packedGroup 2 0x4800f00160034041820d0ad21064000817702e6001c001834b03b6009448b80b700a6031c89f801700090036007800102e6001c006800b045a00cc05f400f80f2003c0008173000e002c0018167002631aa007c00500320006001800b0002049c00480050002001c0068003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28791 : (runProg 6 (evenMask 217) (s28791,get4 s28791 0) p28791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h15 h40 h44 h64 h72 h76 h79 h80 h84 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28791 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3688,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1144,(R (R Z5219 u15 15) u79 79),Z1144,Z1144⟩,⟨(R Z1999 u40 40),Z6354,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2784,(R Z7381 u44 44),Z2784,Z2784⟩⟩,⟨⟨Z194,Z4135,Z194,Z194⟩,⟨Z1329,(R (R Z5292 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2232,(R Z6799 u44 44),Z2232,Z2232⟩,⟨Z2976,(R Z7667 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z504,Z4378,Z504,Z504⟩,⟨(R u93 Z1485 93),Z5592,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z6984 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3101 u128 128),(R Z7823 u44 44),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z936,Z4710,Z936,Z936⟩,⟨Z1735,Z5814,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z7165,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1182,Z1182⟩,⟨(R u109 Z2122 109),(R Z6462 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2842 64),(R Z7524 u44 44),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z281,(R (R Z4202 u15 15) u79 79),Z281,Z281⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6848 u40 40),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z2995,(R Z7710 u40 40),Z2995,Z2995⟩⟩,⟨⟨(R u12 Z567 12),(R Z4522 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1507 29),(R Z5630 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R Z7019 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5986,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2652 u20 20),(R Z7249 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1211 8),(R (R Z5254 u15 15) u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2175,(R (R Z6602 u40 40) u44 44),Z2175,Z2175⟩,⟨Z2878,(R Z7571 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4230 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1406,Z5474,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6875,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3033,(R Z7748 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R Z693 u16 16),(R Z4566 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z5699,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z7099 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u64 (R Z3289 u63 63) 64)⟩,⟨⟨(R u84 Z1036 84),Z5120,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1906 109),Z6102,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z7312 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R (R Z5273 u15 15) u79 79) u100 100),Z1254,Z1254⟩,⟨(R Z2212 u44 44),Z6745,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),(R Z7615 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4329 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1435 u20 20),Z5526,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2338 45),(R Z6951 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3063 64),Z7789,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4639 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1649 80),Z5736,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2552 113),(R Z7130 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3397⟩,⟨⟨Z1107,Z5163,Z1107,Z1107⟩,⟨Z1966,Z6170,Z1966,Z1966⟩,⟨Z2768,(R Z7354 u40 40),Z2768,Z2768⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R Z5224 u15 15) u79 79),Z1148,Z1148⟩,⟨Z2070,(R Z6369 u40 40),Z2070,Z2070⟩,⟨Z2797,(R Z7493 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),(R Z4151 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R (R Z5296 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2238,(R Z6811 u44 44),Z2238,Z2238⟩,⟨Z2983,(R Z7671 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R Z509 u76 76),(R Z4430 u100 100),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5600 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6994 u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7844,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),Z4715,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5835 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2605 113),Z7203,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,(R (R Z5241 u15 15) u79 79),Z1191,Z1191⟩,⟨Z2154,Z6494,Z2154,Z2154⟩,⟨(R u64 Z2849 64),Z7536,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z291,(R (R Z4210 u15 15) u79 79),Z291,Z291⟩,⟨Z1380,Z5439,Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R (R Z6856 u40 40) u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R Z7733 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4535,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1527 93),Z5644,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z7029,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u84 Z1024 84),(R (R Z5069 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1817 u103 103),(R Z6002 u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2663 84),(R (R Z7265 u40 40) u44 44),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1223 u20 20),(R (R Z5259 u15 15) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2179,(R Z6630 u44 44),Z2179,Z2179⟩,⟨(R Z2887 u128 128),Z7588,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4235 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1410,Z5478,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z6891,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3038 127),Z7761,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 Z708 80),Z4594,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1581 93),(R Z5713 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z7108,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3325⟩,⟨⟨(R u84 Z1040 84),Z5125,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1945 u40 40),Z6118,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2748,(R Z7325 u44 44),Z2748,Z2748⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,(R Z6756 u40 40),Z2217,Z2217⟩,⟨Z2949,(R Z7636 u44 44),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1444 84),Z5530,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2358 109),Z6959,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3076 u44 44),(R (R Z7800 u40 40) u44 44),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z883,Z4659,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7138 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩,⟨⟨Z1114,Z5190,Z1114,Z1114⟩,⟨Z1971,Z6194,Z1971,Z1971⟩,⟨Z2772,Z7365,Z2772,Z2772⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R (R Z5228 u15 15) u79 79),Z1167,Z1167⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6406,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u127 Z2818 127),(R Z7504 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z244,Z4163,Z244,Z244⟩,⟨Z1349,(R (R Z5301 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2269,Z6824,Z2269,Z2269⟩,⟨Z2987,(R Z7690 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z516 12),Z4459,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1496 93),Z5606,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,Z3183⟩,⟨⟨(R u84 Z969 84),Z4724,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1763,Z5883,Z1763,Z1763⟩,⟨(R u113 Z2615 113),(R Z7220 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R (R Z5245 u15 15) u79 79),Z1197,Z1197⟩,⟨(R Z2159 u44 44),Z6534,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z2858 64),(R Z7542 u40 40),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4215 u15 15) u79 79) u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1390,Z5455,Z1390,Z1390⟩,⟨(R u45 Z2308 45),(R Z6860 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3021 u63 63),Z7738,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨(R u93 Z1531 93),(R Z5655 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z7057,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u84 Z1028 84),(R Z5092 u100 100),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1834,Z6022,Z1834,Z1834⟩,⟨(R u84 Z2672 84),(R Z7270 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1232 84),(R (R Z5264 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2184,Z6682,Z2184,Z2184⟩,⟨(R Z2892 u128 128),(R Z7598 u44 44),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4240 u15 15) u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u12 Z1416 12),(R Z5486 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2330 45),Z6896,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3049,(R Z7772 u40 40),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z819 80),Z4607,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5722,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2528 49),Z7112,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨(R u93 Z1070 93),Z5141,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1953,Z6130,Z1953,Z1953⟩,⟨Z2755,Z7337,Z2755,Z2755⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z5282 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2221,(R Z6771 u40 40),Z2221,Z2221⟩,⟨Z2959,(R Z7652 u40 40),Z2959,Z2959⟩⟩,⟨⟨(R u12 Z471 12),Z4351,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1452,Z5538,Z1452,Z1452⟩,⟨(R u109 Z2362 109),Z6971,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3086,(R Z7806 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R Z907 u20 20),Z4675,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5783 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7148 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩,⟨⟨Z1131,(R (R Z5211 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1975,Z6241,Z1975,Z1975⟩,⟨Z2776,(R Z7371 u40 40),Z2776,Z2776⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,(R (R Z5232 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u109 Z2110 109),Z6450,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2831 127),Z7509,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u8 Z261 8),Z4182,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1355,(R (R Z5307 u15 15) u79 79),Z1355,Z1355⟩,⟨(R (R Z2290 u76 76) u100 100),Z6833,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2991,(R Z7706 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4498,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),Z5619,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u128 128),(R Z7011 u40 40),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u84 Z1016 84),(R (R Z5061 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1783,Z5958,Z1783,Z1783⟩,⟨Z2628,(R Z7231 u44 44),Z2628,Z2628⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1203,Z1203⟩,⟨Z2165,(R Z6569 u40 40),Z2165,Z2165⟩,⟨Z2870,(R Z7547 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4223 u15 15) u79 79) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1396,Z5461,Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R Z6865 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R Z7743 u40 40),Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4547,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5660,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z7083,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u84 Z1032 84),Z5116,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1871,(R Z6070 u40 40),Z1871,Z1871⟩,⟨Z2705,Z7280,Z2705,Z2705⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1240 84),(R (R (R (R Z5269 u15 15) u79 79) u100 100) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2188,Z6726,Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R Z7609 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z4247 u15 15) u79 79),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u12 Z1423 12),Z5501,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2334 45),(R Z6925 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3056,(R Z7777 u44 44),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4616,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1638 80),(R Z5729 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2532 49),(R Z7121 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩,⟨⟨(R u93 Z1083 93),Z5158,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R Z6139 u40 40),Z1960,Z1960⟩,⟨Z2760,Z7341,Z2760,Z2760⟩,Z3639⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3966,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1322,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1322,Z1322⟩,⟨Z2225,Z6793,Z2225,Z2225⟩,⟨Z2970,(R Z7662 u40 40),Z2970,Z2970⟩⟩,⟨⟨Z484,Z4358,Z484,Z484⟩,⟨(R u29 Z1473 29),Z5581,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6975 u44 44),Z2382,Z2382⟩,⟨Z3094,(R Z7818 u44 44),Z3094,Z3094⟩⟩,⟨⟨(R u84 Z922 84),Z4699,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R Z7153 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3488⟩,⟨⟨Z1137,(R (R Z5215 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1994,Z6254,Z1994,Z1994⟩,⟨Z2780,(R Z7377 u44 44),Z2780,Z2780⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R (R Z5220 u15 15) u79 79),Z1145,Z1145⟩,⟨(R Z2000 u40 40),Z6358,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2785,Z7383,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R Z5293 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2235,Z6802,Z2235,Z2235⟩,⟨Z2978,(R Z7668 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R Z506 u76 76),Z4403,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1486 93),Z5593,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6985 u44 44),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R Z3103 u128 128),(R Z7825 u44 44),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z953,Z4711,Z953,Z953⟩,⟨Z1736,(R Z5821 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z7180 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1184,(R (R Z5238 u15 15) u79 79),Z1184,Z1184⟩,⟨Z2133,(R Z6466 u44 44),Z2133,Z2133⟩,⟨Z2844,(R Z7531 u40 40),Z2844,Z2844⟩⟩,⟨⟨Z282,(R (R Z4203 u15 15) u79 79),Z282,Z282⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R Z6849 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2996,(R Z7712 u44 44),Z2996,Z2996⟩⟩,⟨⟨(R u12 Z568 12),(R Z4523 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1508 29),Z5635,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),(R Z7020 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1021 84),(R (R Z5066 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5990,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2653 u20 20),(R Z7250 u44 44),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1215 8),(R (R Z5255 u15 15) u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2176,(R Z6606 u40 40),Z2176,Z2176⟩,⟨Z2879,Z7573,Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4231 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1407,Z5475,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6876,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3034,(R Z7749 u44 44),Z3034,Z3034⟩⟩,⟨⟨(R Z694 u16 16),(R Z4575 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5702,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z7100 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3318⟩,⟨⟨(R u84 Z1037 84),Z5121,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1920 u103 103),Z6105,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R Z7313 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5274 u15 15) u79 79) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2213 u44 44),Z6750,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2939 113),(R Z7616 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4330 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,Z5527,Z1440,Z1440⟩,⟨(R u45 Z2339 45),(R Z6952 u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3065 64),(R (R Z7797 u40 40) u44 44),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4643 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u128 128),Z5739,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2553 113),Z7131,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩,⟨⟨Z1108,Z5174,Z1108,Z1108⟩,⟨Z1967,Z6182,Z1967,Z1967⟩,⟨Z2769,(R Z7355 u44 44),Z2769,Z2769⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1154,Z1154⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6370 u40 40),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2810,Z7501,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z5298 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2239,Z6815,Z2239,Z2239⟩,⟨Z2984,Z7680,Z2984,Z2984⟩⟩,⟨⟨(R Z511 u76 76),(R Z4439 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1491 93),Z5601,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2466,Z6996,Z2466,Z2466⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7846,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z962,Z4716,Z962,Z962⟩,⟨(R Z1760 u100 100),Z5847,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2612 113),(R Z7207 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R (R Z5242 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2156,(R Z6506 u44 44),Z2156,Z2156⟩,⟨(R u64 Z2851 64),(R (R Z7539 u40 40) u44 44),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z292,(R (R Z4211 u15 15) u79 79),Z292,Z292⟩,⟨Z1383,Z5441,Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z6857 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3009,(R Z7734 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4538,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z5648,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R Z7045 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u84 Z1025 84),(R (R Z5070 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,Z6006,Z1821,Z1821⟩,⟨Z2665,(R Z7266 u40 40),Z2665,Z2665⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2180,(R Z6634 u44 44),Z2180,Z2180⟩,⟨(R Z2888 u128 128),(R Z7589 u40 40),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4236 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6892,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3042 127),(R (R Z7769 u40 40) u44 44),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u80 Z711 80),Z4595,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5714 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2524 49),Z7109,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u84 Z1041 84),Z5129,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1946 u40 40),Z6121,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2749,Z7332,Z2749,Z2749⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2218,(R Z6757 u44 44),Z2218,Z2218⟩,⟨Z2950,Z7638,Z2950,Z2950⟩⟩,⟨⟨(R u65 Z452 65),Z4342,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1446,(R Z5534 u103 103),Z1446,Z1446⟩,⟨(R u109 Z2359 109),Z6962,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3080,(R (R Z7801 u40 40) u44 44),Z3080,Z3080⟩⟩,⟨⟨Z901,Z4663,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5750,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7145 u40 40) u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩,⟨⟨Z1117,(R (R Z5208 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1972,(R Z6202 u40 40),Z1972,Z1972⟩,⟨Z2773,Z7367,Z2773,Z2773⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1171,(R (R Z5229 u15 15) u79 79),Z1171,Z1171⟩,⟨(R (R Z2082 u72 72) u100 100),Z6414,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2820,(R Z7505 u44 44),Z2820,Z2820⟩⟩,⟨⟨Z247,Z4174,Z247,Z247⟩,⟨Z1350,(R (R Z5303 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2271,Z6826,Z2271,Z2271⟩,⟨Z2988,(R Z7697 u40 40),Z2988,Z2988⟩⟩,⟨⟨(R u12 Z520 12),Z4462,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5610 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u80 Z2474 80),Z7004,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u84 Z970 84),(R (R Z5058 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,Z5907,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7224,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,(R (R Z5247 u15 15) u79 79),Z1198,Z1198⟩,⟨(R Z2160 u44 44),(R Z6538 u40 40),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2863 u40 40),(R Z7543 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4216 u15 15) u79 79) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1392,(R Z5456 u103 103),Z1392,Z1392⟩,⟨(R u45 Z2309 45),(R Z6861 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3023,Z7739,Z3023,Z3023⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4543,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5656,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z7059,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u84 Z1029 84),Z5093,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6034,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2675 u100 100),(R Z7272 u44 44),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1234 84),(R (R Z5265 u15 15) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2185,Z6683,Z2185,Z2185⟩,⟨Z2893,(R (R Z7605 u40 40) u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4242 u15 15) u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1417,Z5490,Z1417,Z1417⟩,⟨(R u45 Z2331 45),Z6898,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,(R Z7773 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4608,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1606,Z5723,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z7115,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩,⟨⟨(R u93 Z1076 93),Z5144,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,Z6134,Z1954,Z1954⟩,⟨Z2756,Z7338,Z2756,Z2756⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R (R Z5283 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2222,(R Z6772 u44 44),Z2222,Z2222⟩,⟨Z2961,(R Z7653 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u12 Z472 12),Z4354,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u84 Z1454 84),Z5539,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2363 109),Z6972,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3087,(R Z7809 u40 40),Z3087,Z3087⟩⟩,⟨⟨Z908,Z4679,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5786 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7149 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3454⟩,⟨⟨Z1133,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1133,Z1133⟩,⟨Z1976,Z6249,Z1976,Z1976⟩,⟨Z2777,(R Z7372 u40 40),Z2777,Z2777⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R (R Z5233 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u109 Z2115 109),Z6451,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),Z7510,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z262 8),Z4183,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1356,(R (R Z5308 u15 15) u79 79),Z1356,Z1356⟩,⟨(R Z2291 u76 76),Z6836,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2992,(R Z7707 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4503,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5621,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),(R Z7013 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5062 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨Z2645,(R Z7240 u40 40),Z2645,Z2645⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1204 8),(R (R Z5251 u15 15) u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2170,(R Z6570 u40 40),Z2170,Z2170⟩,⟨Z2872,(R Z7550 u44 44),Z2872,Z2872⟩⟩,⟨⟨Z300,(R (R (R Z4224 u15 15) u79 79) u103 103),Z300,Z300⟩,⟨Z1400,(R Z5464 u100 100),Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z6866 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3030 127),(R Z7744 u40 40),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4548,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5672 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R Z7087 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u84 Z1033 84),(R Z5117 u100 100),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u45 Z1873 45),(R Z6074 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z7285,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1242,(R (R (R Z5270 u15 15) u79 79) u100 100),Z1242,Z1242⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R Z7610 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4248 u15 15) u79 79),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u12 Z1425 12),Z5503,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),Z6946,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3057 64),(R Z7779 u44 44),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4623 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5730 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2549 113),Z7125,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3393⟩,⟨⟨Z1091,Z5159,Z1091,Z1091⟩,⟨Z1961,(R Z6142 u44 44),Z1961,Z1961⟩,⟨Z2762,(R Z7345 u40 40),Z2762,Z2762⟩,Z3641⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z4123 u15 15) u79 79),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1323,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1323,Z1323⟩,⟨Z2229,Z6794,Z2229,Z2229⟩,⟨Z2972,(R Z7663 u40 40),Z2972,Z2972⟩⟩,⟨⟨Z492,Z4359,Z492,Z492⟩,⟨(R u29 Z1474 29),Z5582,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6976,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3098,(R Z7819 u44 44),Z3098,Z3098⟩⟩,⟨⟨(R u84 Z924 84),Z4702,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1726,Z5798,Z1726,Z1726⟩,⟨(R u49 Z2588 49),(R Z7154 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3489⟩,⟨⟨Z1140,(R (R Z5216 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1995,(R Z6262 u40 40),Z1995,Z1995⟩,⟨Z2781,(R Z7378 u44 44),Z2781,Z2781⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R (R Z5222 u15 15) u79 79),Z1146,Z1146⟩,⟨(R Z2001 u40 40),Z6362,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2786,Z7390,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,(R (R Z5294 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2236,Z6803,Z2236,Z2236⟩,⟨Z2979,(R Z7669 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R Z507 u76 76),Z4411,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1487 93),Z5595,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6992,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R Z3104 u128 128),(R Z7830 u44 44),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z954,Z4712,Z954,Z954⟩,⟨Z1737,(R Z5832 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z7181 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1186,Z1186⟩,⟨Z2136,Z6470,Z2136,Z2136⟩,⟨(R u64 Z2845 64),(R Z7532 u44 44),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z283,(R (R Z4206 u15 15) u79 79),Z283,Z283⟩,⟨Z1368,Z5427,Z1368,Z1368⟩,⟨(R u45 Z2298 45),Z6851,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,(R Z7716 u44 44),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z573 12),Z4527,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1509 29),Z5636,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),Z7022,(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5067 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5994,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2659,(R Z7257 u40 40),Z2659,Z2659⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1217 8),(R (R Z5256 u15 15) u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2177,(R Z6610 u40 40),Z2177,Z2177⟩,⟨Z2882,(R Z7580 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4233 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z5476,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6878,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,(R Z7751 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R Z695 u16 16),(R Z4579 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z5705,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z7102,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3319⟩,⟨⟨(R u84 Z1038 84),Z5123,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1924,Z6106,Z1924,Z1924⟩,⟨(R Z2731 u125 125),Z7323,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2214 u44 44),Z6751,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2942 u125 125),Z7625,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4331 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1441 84),Z5528,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2356 109),Z6954,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3067,(R (R Z7798 u40 40) u44 44),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,Z5744,Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z7134,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩,⟨⟨Z1111,Z5175,Z1111,Z1111⟩,⟨Z1968,Z6186,Z1968,Z1968⟩,⟨Z2770,(R Z7362 u40 40),Z2770,Z2770⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R (R Z5226 u15 15) u79 79),Z1155,Z1155⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6371 u40 40),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u127 Z2815 127),Z7502,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R (R Z5299 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2240,(R Z6821 u40 40),Z2240,Z2240⟩,⟨Z2985,Z7688,Z2985,Z2985⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u93 Z1493 93),Z5603,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2468 80),(R Z7001 u40 40),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3158⟩,⟨⟨(R u84 Z967 84),Z4722,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1761 u100 100),Z5848,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2613 113),(R Z7208 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,(R (R Z5243 u15 15) u79 79),Z1195,Z1195⟩,⟨(R Z2157 u44 44),Z6522,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2853,(R Z7540 u40 40),Z2853,Z2853⟩⟩,⟨⟨Z293,(R (R Z4212 u15 15) u79 79),Z293,Z293⟩,⟨Z1384,Z5445,Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R Z6858 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3015,Z7735,Z3015,Z3015⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4539,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1529 93),(R Z5653 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z7050,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u84 Z1026 84),(R (R Z5071 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1822,Z6014,Z1822,Z1822⟩,⟨(R u84 Z2667 84),(R Z7267 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1229,(R (R Z5261 u15 15) u79 79),Z1229,Z1229⟩,⟨Z2182,Z6662,Z2182,Z2182⟩,⟨(R Z2890 u128 128),(R Z7590 u44 44),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4238 u15 15) u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,(R Z5484 u103 103),Z1413,Z1413⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6893 u40 40),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u127 Z3043 127),(R Z7770 u40 40),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u80 Z712 80),Z4599,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1590 93),(R Z5717 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z7110 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3333⟩,⟨⟨Z1042,Z5132,Z1042,Z1042⟩,⟨(R Z1948 u40 40),Z6122,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2750,(R Z7335 u40 40),Z2750,Z2750⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,Z6759,Z2219,Z2219⟩,⟨Z2952,(R Z7644 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z455,Z4347,Z455,Z455⟩,⟨(R u84 Z1448 84),Z5535,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2360 109),(R Z6964 u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3081,(R Z7803 u40 40),Z3081,Z3081⟩⟩,⟨⟨(R Z905 u20 20),Z4667,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5772 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7146 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3439⟩,⟨⟨Z1119,(R (R Z5209 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1973,(R Z6206 u44 44),Z1973,Z1973⟩,⟨Z2774,Z7368,Z2774,Z2774⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R (R Z5230 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2083,(R Z6418 u40 40),Z2083,Z2083⟩,⟨(R u127 Z2822 127),Z7506,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u8 Z250 8),Z4175,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1353,(R (R Z5304 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2274,(R Z6831 u40 40),Z2274,Z2274⟩,⟨Z2989,(R Z7698 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z522 12),Z4464,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),(R Z5617 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),(R (R Z7009 u40 40) u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u84 Z971 84),(R (R Z5059 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z7227,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,(R (R (R Z5248 u15 15) u79 79) u100 100),Z1199,Z1199⟩,⟨(R Z2162 u44 44),(R Z6542 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2867,(R Z7544 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4219 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨(R u45 Z2310 45),(R Z6863 u44 44),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 Z3026 127),(R (R Z7741 u40 40) u44 44),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4544,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),Z5657,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z7060 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u84 Z1030 84),Z5096,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1842 u44 44),Z6054,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2681,(R Z7273 u44 44),Z2681,Z2681⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3839,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,(R (R Z5266 u15 15) u79 79),Z1236,Z1236⟩,⟨Z2186,(R Z6723 u40 40),Z2186,Z2186⟩,⟨(R u49 Z2895 49),(R Z7607 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4243 u15 15) u79 79),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u12 Z1419 12),Z5492,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2332 45),(R Z6909 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3053 64),(R Z7774 u40 40),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4611,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u64 Z1624 64),(R Z5725 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2530 49),Z7119,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3341⟩,⟨⟨(R u93 Z1077 93),(R Z5150 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R Z6137 u40 40),Z1956,Z1956⟩,⟨Z2757,Z7339,Z2757,Z2757⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3889,Z139,Z139⟩,⟨Z1307,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1307,Z1307⟩,⟨Z2223,Z6773,Z2223,Z2223⟩,⟨Z2962,(R (R Z7660 u40 40) u44 44),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z475 12),Z4355,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u84 Z1457 84),Z5540,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2364 109),Z6973,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3088,(R Z7810 u40 40),Z3088,Z3088⟩⟩,⟨⟨(R u84 Z920 84),Z4695,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5792 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7150 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3455⟩,⟨⟨Z1134,(R (R Z5213 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1989,Z6250,Z1989,Z1989⟩,⟨Z2778,(R Z7374 u40 40),Z2778,Z2778⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,(R (R Z5235 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u109 Z2116 109),Z6454,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,(R Z7514 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4199 u15 15) u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1357,(R (R Z5310 u15 15) u79 79),Z1357,Z1357⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6840 u40 40),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z2993,(R Z7708 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R Z562 u76 76),Z4506,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),Z5623,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z7016 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨(R Z2650 u20 20),(R Z7241 u44 44),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1205,(R (R Z5252 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2171,(R Z6574 u44 44),Z2171,Z2171⟩,⟨Z2873,Z7559,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4226 u15 15) u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1403,(R (R Z5465 u100 100) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z6867 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3031 127),(R Z7745 u40 40),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z671,(R Z4555 u100 100),Z671,Z671⟩,⟨Z1552,Z5674,Z1552,Z1552⟩,⟨(R u113 Z2516 113),(R Z7088 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨(R u84 Z1034 84),Z5118,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1885 45),Z6078,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2713 113),Z7290,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3856,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1245 84),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2209,(R Z6740 u40 40),Z2209,Z2209⟩,⟨(R u113 Z2928 113),(R Z7612 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4318,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u12 Z1429 12),Z5504,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2336 45),Z6947,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3059 64),(R Z7780 u44 44),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1644 80),Z5734,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),Z7126,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩,⟨⟨Z1095,Z5161,Z1095,Z1095⟩,⟨Z1962,Z6146,Z1962,Z1962⟩,⟨Z2763,(R Z7346 u44 44),Z2763,Z2763⟩,Z3642⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4130,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1327,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1327,Z1327⟩,⟨Z2230,Z6797,Z2230,Z2230⟩,⟨Z2973,(R Z7664 u40 40),Z2973,Z2973⟩⟩,⟨⟨Z495,Z4362,Z495,Z495⟩,⟨(R u29 Z1483 29),Z5584,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),Z6977,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3099 u128 128),(R Z7820 u44 44),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z927,Z4703,Z927,Z927⟩,⟨Z1733,Z5807,Z1733,Z1733⟩,⟨(R u49 Z2589 49),(R Z7155 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3491⟩,⟨⟨Z1142,(R (R Z5217 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1996,(R Z6266 u44 44),Z1996,Z1996⟩,⟨Z2782,(R Z7379 u44 44),Z2782,Z2782⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1147,(R (R Z5223 u15 15) u79 79),Z1147,Z1147⟩,⟨(R Z2002 u40 40),Z6366,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2787,Z7489,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R Z4150 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R (R Z5295 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2237,(R Z6810 u40 40),Z2237,Z2237⟩,⟨Z2982,(R Z7670 u44 44),Z2982,Z2982⟩⟩,⟨⟨(R Z508 u76 76),Z4426,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),Z5596,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6993 u40 40),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7835,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z4714,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1755,(R Z5833 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z7185,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,(R (R Z5240 u15 15) u79 79),Z1190,Z1190⟩,⟨Z2145,Z6478,Z2145,Z2145⟩,⟨Z2847,Z7533,Z2847,Z2847⟩⟩,⟨⟨Z290,(R (R Z4207 u15 15) u79 79),Z290,Z290⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨(R u45 Z2299 45),Z6853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,Z7725,Z2998,Z2998⟩⟩,⟨⟨(R u12 Z579 12),Z4534,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1510 29),Z5640,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z7028,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u84 Z1023 84),(R (R Z5068 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1815 u100 100),(R Z5998 u40 40),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2661 84),(R Z7258 u44 44),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2178,(R Z6614 u40 40),Z2178,Z2178⟩,⟨Z2885,(R Z7581 u44 44),Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4234 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1409,Z5477,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3037 127),(R Z7752 u44 44),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z696,(R Z4583 u100 100),Z696,Z696⟩,⟨(R u93 Z1580 93),(R Z5711 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z7107,Z2522,Z2522⟩,Z3320⟩,⟨⟨(R u84 Z1039 84),Z5124,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨Z2734,(R Z7324 u40 40),Z2734,Z2734⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2215,Z6755,Z2215,Z2215⟩,⟨Z2946,(R Z7635 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4334,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1443,Z5529,Z1443,Z1443⟩,⟨(R u109 Z2357 109),Z6956,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3070 64),(R (R Z7799 u40 40) u44 44),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4655,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5747,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7137 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩,⟨⟨Z1112,Z5176,Z1112,Z1112⟩,⟨Z1969,Z6190,Z1969,Z1969⟩,⟨Z2771,(R Z7363 u44 44),Z2771,Z2771⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1158,Z1158⟩,⟨(R (R Z2080 u72 72) u103 103),Z6402,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2817,Z7503,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1348,(R (R Z5300 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2241,(R Z6822 u44 44),Z2241,Z2241⟩,⟨Z2986,(R Z7689 u40 40),Z2986,Z2986⟩⟩,⟨⟨(R u12 Z515 12),Z4455,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1494 93),Z5605,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),(R Z7002 u44 44),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u84 Z968 84),Z4723,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1762 u100 100),Z5869,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2614 113),(R Z7219 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R (R Z5244 u15 15) u79 79),Z1196,Z1196⟩,⟨(R Z2158 u44 44),Z6526,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z2855 64),(R Z7541 u40 40),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4214 u15 15) u79 79) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1385,Z5448,Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R Z6859 u40 40),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3020 u63 63),Z7736,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4540,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1530 93),Z5654,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z7056,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u84 Z1027 84),Z5091,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1828,Z6018,Z1828,Z1828⟩,⟨(R u84 Z2669 84),(R Z7269 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1231,(R (R Z5262 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2183,Z6681,Z2183,Z2183⟩,⟨(R Z2891 u128 128),(R Z7597 u40 40),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4239 u15 15) u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1414,(R Z5485 u103 103),Z1414,Z1414⟩,⟨Z2329,(R Z6894 u44 44),Z2329,Z2329⟩,⟨(R u127 Z3044 127),(R Z7771 u40 40),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z722,Z4603,Z722,Z722⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5721,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2526 49),(R Z7111 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3335⟩,⟨⟨(R u29 Z1044 29),Z5139,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1951,Z6126,Z1951,Z1951⟩,⟨Z2754,(R Z7336 u44 44),Z2754,Z2754⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,Z6760,Z2220,Z2220⟩,⟨Z2958,(R Z7645 u44 44),Z2958,Z2958⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨(R u84 Z1450 84),Z5536,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2361 109),Z6966,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3082,(R Z7805 u40 40),Z3082,Z3082⟩⟩,⟨⟨(R Z906 u20 20),Z4668,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5777 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z7147 u40 40),Z2575,Z2575⟩,Z3451⟩,⟨⟨Z1124,(R (R Z5210 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1974,Z6238,Z1974,Z1974⟩,⟨Z2775,(R (R Z7370 u40 40) u44 44),Z2775,Z2775⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,(R (R Z5231 u15 15) u79 79),Z1173,Z1173⟩,⟨(R u45 Z2084 45),Z6449,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2828 127),Z7507,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u8 Z259 8),Z4179,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1354,(R (R Z5305 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2280,(R Z6832 u44 44),Z2280,Z2280⟩,⟨Z2990,(R (R Z7705 u40 40) u44 44),Z2990,Z2990⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4495,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2479 80),(R Z7010 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z988,(R (R Z5060 u15 15) u79 79),Z988,Z988⟩,⟨Z1773,Z5957,Z1773,Z1773⟩,⟨Z2626,(R Z7230 u40 40),Z2626,Z2626⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R (R Z5249 u15 15) u79 79),Z1201,Z1201⟩,⟨Z2164,Z6554,Z2164,Z2164⟩,⟨Z2869,(R Z7546 u44 44),Z2869,Z2869⟩⟩,⟨⟨Z298,(R (R Z4220 u15 15) u79 79),Z298,Z298⟩,⟨Z1395,Z5460,Z1395,Z1395⟩,⟨(R u45 Z2312 45),(R Z6864 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3028,(R Z7742 u40 40),Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4546,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5659,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R Z7061 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u84 Z1031 84),Z5099,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6062,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),(R Z7276 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1238 84),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2187,(R Z6724 u44 44),Z2187,Z2187⟩,⟨Z2916,(R Z7608 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z4246 u15 15) u79 79),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1420,Z5499,Z1420,Z1420⟩,⟨(R u45 Z2333 45),(R Z6910 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3054,(R Z7776 u44 44),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4615,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1627 u16 16),(R Z5728 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2531 49),(R Z7120 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3385⟩,⟨⟨(R u93 Z1082 93),(R Z5157 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,(R Z6138 u40 40),Z1957,Z1957⟩,⟨Z2758,Z7340,Z2758,Z2758⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3892,Z141,Z141⟩,⟨Z1321,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1321,Z1321⟩,⟨Z2224,Z6776,Z2224,Z2224⟩,⟨Z2965,(R Z7661 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4356,Z478,Z478⟩,⟨(R Z1462 u76 76),Z5568,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2365 109),(R Z6974 u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3092,(R Z7815 u40 40),Z3092,Z3092⟩⟩,⟨⟨(R u84 Z921 84),Z4698,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,(R Z5793 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z7152 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩,⟨⟨Z1135,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1135,Z1135⟩,⟨Z1990,Z6251,Z1990,Z1990⟩,⟨Z2779,(R Z7375 u40 40),Z2779,Z2779⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R (R Z5236 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u109 Z2121 109),Z6458,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z7523 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z267,(R (R Z4200 u15 15) u79 79),Z267,Z267⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6841 u44 44),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z2994,(R Z7709 u40 40),Z2994,Z2994⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4518,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),(R Z5625 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R Z7017 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5064 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1791,Z5978,Z1791,Z1791⟩,⟨(R Z2651 u20 20),Z7245,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1209 8),(R (R Z5253 u15 15) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2174,Z6586,Z2174,Z2174⟩,⟨Z2876,(R Z7570 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R Z326 u15 15),(R (R Z4227 u15 15) u79 79),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1405,(R Z5468 u100 100),Z1405,Z1405⟩,⟨(R u109 Z2317 109),Z6874,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3032 127),(R Z7746 u40 40),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4563 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R Z5684 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z7096,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨(R u84 Z1035 84),(R Z5119 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1905 109),Z6081,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7308,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1251 u72 72),(R (R (R Z5272 u15 15) u79 79) u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2210 u44 44),(R Z6741 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2933 113),(R Z7614 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1432 12),Z5506,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2337 45),Z6948,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3061,Z7784,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4635 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1646 80),Z5735,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2551 113),(R Z7129 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3395⟩,⟨⟨Z1101,Z5162,Z1101,Z1101⟩,⟨Z1963,Z6154,Z1963,Z1963⟩,⟨Z2764,Z7347,Z2764,Z2764⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4131,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1328,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1328,Z1328⟩,⟨Z2231,(R Z6798 u40 40),Z2231,Z2231⟩,⟨Z2975,(R Z7665 u40 40),Z2975,Z2975⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨(R u93 Z1484 93),Z5587,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z6979,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3100 u128 128),(R Z7821 u44 44),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z934,Z4704,Z934,Z934⟩,⟨Z1734,Z5809,Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z7156 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩,⟨⟨Z1143,(R (R Z5218 u15 15) u79 79),Z1143,Z1143⟩,⟨(R Z1998 u40 40),Z6350,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2783,(R Z7380 u44 44),Z2783,Z2783⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28791 ok28791)
