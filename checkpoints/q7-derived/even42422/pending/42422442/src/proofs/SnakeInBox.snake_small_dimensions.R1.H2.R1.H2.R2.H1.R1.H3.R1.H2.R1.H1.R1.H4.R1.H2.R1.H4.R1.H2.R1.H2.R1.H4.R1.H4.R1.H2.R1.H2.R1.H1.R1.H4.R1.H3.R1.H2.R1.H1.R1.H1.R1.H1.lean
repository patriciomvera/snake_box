import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s26741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 936833943771676680) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854107422429315212) (lf 8707529810309797806088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936145) (lf 140751984918616) (lf 17248936145) (lf 17248936145))) (node (node (lf 92369178402950) (lf 85772107743256) (lf 92369178402950) (lf 92369178402950)) (node (lf 61026049777679) (lf 738675560972320788) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 9445669789237164769288) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760913527000) (lf 1153030364848504880) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 117108525670547) (lf 9371810766343270563868) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416524441) (lf 882795697320525860) (lf 12416524441) (lf 12416524441)) (node (lf 6376054815) (lf 135249460641806) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 9445831958406169002064) (lf 3424537) (lf 3424537))) (node (node (lf 237595) (lf 7822338316140471222316) (lf 237595) (lf 237595)) (node (lf 5704884293) (lf 936856485035114564) (lf 5704884293) (lf 5704884293)) (node (lf 7986864231) (lf 9445669796933746163734) (lf 7986864231) (lf 7986864231)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 95668786282536) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 10403020812) (lf 101716168335525) (lf 101716168335525)) (node (lf 15034097868) (lf 114358336749576) (lf 15034097868) (lf 15034097868)) (node (lf 16577880243) (lf 9002758795676143108132) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049483) (lf 7822176175558769311768) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605737) (lf 16845553686) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288983) (lf 7305550241306580729868) (lf 6510288983) (lf 6510288983)) (node (lf 14093884494345342271550) (lf 8560226100085774745656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7822230220957683957892) (lf 7527055295275178770462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 828753601303609382) (lf 1400987) (lf 1400987)) (node (lf 1585337444088873040) (lf 107762072190996) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3260709)) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 5436399685) (lf 1130522267014070342) (lf 5436399685) (lf 5436399685)) (node (lf 7047258153) (lf 140748495257636) (lf 7047258153) (lf 7047258153)) (lf 3244397))) (node (node (node (lf 1105927) (lf 98967723868206) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 1062934733606715404) (lf 3154485291) (lf 3154485291)) (node (lf 12544308436063486623764) (lf 9445480638052814864392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826975260759) (lf 9003056033251550101540) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96217938911371) (lf 117657945423896) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 11007123492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564368537) (lf 140746884644876) (lf 14564368537) (lf 14564368537)) (node (lf 17249067201) (lf 9445669822222513602628) (lf 17249067201) (lf 17249067201))) (node (node (lf 963857191877664914) (lf 9371909846634584522782) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953559197) (lf 1130538757541249062) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 8560262109091584475156) (lf 1925349) (lf 1925349)) (lf 3309873)) (node (node (lf 99517413531813) (lf 139652339056726) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159889) (lf 1098992668690514000) (lf 7047159889) (lf 7047159889)) (node (lf 7315742797) (lf 108863999754296) (lf 7315742797) (lf 7315742797)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1753174) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 1130504671069667342) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9002984002601856041108) (lf 9002893888271801679880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001705) (lf 9445705834526858215462) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 7822131141761518780444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 15570526312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 9445669791436188024844) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 8707836089169320017990) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028832560971784) (lf 8265096200508301541416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325167) (lf 134150821412912) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 7969732112650693017622) (lf 15906709733) (lf 15906709733)) (lf 3375437)) (node (node (lf 10847144907794660253702) (lf 1130484879457419272) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124497688531386436) (lf 1130537662861443182) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 114362497499206) (lf 8523735143) (lf 8523735143)) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1044920334828765192) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449698375) (lf 7305586267904576503816) (lf 7449698375) (lf 7449698375)) (node (lf 17248886993) (lf 135255500439656) (lf 17248886993) (lf 17248886993))) (node (node (lf 9597722763) (lf 6346391613663047041048) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 1130504671472320532) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609976533143) (lf 9445705818034183798792) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153056760108089528) (lf 1108004263508508720) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 117108525703317) (lf 9371909845535072895004) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564861) (lf 1130522264732368932) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 7969876223440722624526) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 8781713147352444665944) (lf 3473693) (lf 3473693))) (node (node (lf 1269907) (lf 98967723868206) (lf 1269907) (lf 1269907)) (node (lf 125358554316997) (lf 1044942876092203076) (lf 125358554316997) (lf 125358554316997)) (node (lf 6912794663) (lf 8707908120375079010326) (lf 6912794663) (lf 6912794663)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 112161460944936) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 1130494775330652172) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916691) (lf 130851011411976) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 1044925280483147812) (lf 7852679221) (lf 7852679221))) (node (node (lf 112710479093893) (lf 7084324427007554584600) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 882790749182656534) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 82472767504396) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099197104318) (lf 7674737355146901635140) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47830836387863) (lf 9371756724247253647390) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575925) (lf 891803996086911014) (lf 4362575925) (lf 4362575925)) (node (lf 141302345441489) (lf 129752305074196) (lf 141302345441489) (lf 141302345441489)) (lf 3211559)) (node (node (lf 122606218043535) (lf 7896125296833490157620) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973352519) (lf 1071965573368102982) (lf 5973352519) (lf 5973352519)) (node (lf 15638257833) (lf 118758396592166) (lf 15638257833) (lf 15638257833)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 116559910174766) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 1130538755796418572) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319301) (lf 972852292208689160) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684411689229664342) (lf 1044926379994775590) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 95667109314694) (lf 7896071238244798824472) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 1269808) (lf 134702322573477) (lf 134702322573477)) (node (lf 1558297153620230170) (lf 7231871351402665394188) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 17248821441) (lf 8707908145663846449220) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 7084324435803647606824) (lf 1253401) (lf 1253401)) (node (lf 864795044384964764) (lf 107762541953072) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990891) (lf 8707908119275567382548) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 125906229469349) (lf 7896161332227578953792) (lf 125906229469349) (lf 125906229469349)) (node (lf 630859) (lf 1153035862406725659) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 129754720993336) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 116561118134336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 936833944174329870) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 7969885227341442498568) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 9445804913718660546598) (lf 16577798329) (lf 16577798329))) (node (node (lf 46731190509587) (lf 7822176177757792567324) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638497305) (lf 15973179502) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 8707908114877520871436) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 9003056051943247773766) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 95669054717996) (lf 101715094462601) (lf 101715094462601)) (node (lf 70922862534705) (lf 1130511270958104632) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 1107967979624464406) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 127005338443943) (lf 738675560167014408) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886871749) (lf 76974940848136) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 134153707094086) (lf 16040943791) (lf 16040943791)) (lf 95667712540696)))) (node (node (node (node (lf 1204359) (lf 95668115193886) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 1130534357481406472) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920488879407054862) (lf 8707538817509052563464) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140753462165712) (lf 140753461313646) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7453250302387237781643) (lf 7084261376612771282968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 936833944576983060) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 9445777875628221857800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 1153052355081388080) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 6641602572536254922782) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 1130533259848810532) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 9445624756539425865742) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 9445831962804215513176) (lf 3408159) (lf 3408159))) (node (node (lf 1279038238836817932) (lf 117659421818926) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839556) (lf 1130534361507938372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257831) (lf 101166076067876) (lf 15638257831) (lf 15638257831)) (lf 3260771))) (node (node (node (lf 11074084997) (lf 95669054717996) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 891797947766325260) (lf 128104447385737) (lf 128104447385737)) (node (lf 1089988771796639890) (lf 8707601867903835865096) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662549) (lf 7969885242734605287460) (lf 16443662549) (lf 16443662549))) (node (node (lf 918820095354028164) (lf 7084333434206809341976) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 936833944711200790) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 9395634188) (lf 123709622509781) (lf 123709622509781)) (node (lf 8658083905) (lf 9002902928456405270596) (lf 8658083905) (lf 8658083905))) (node (node (lf 118207768879251) (lf 117658348077086) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 1130522264866586662) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 7674674278363839266836) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326247)) (node (node (lf 999903581552459918) (lf 117660629778496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5973270537) (lf 1130538759688732742) (lf 5973270537) (lf 5973270537)) (node (lf 1925227) (lf 13153894448) (lf 1925227) (lf 1925227)) (lf 3277173))) (node (node (node (lf 4764917767) (lf 1474612) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 10403037198) (lf 1417261) (lf 1417261)) (node (lf 134704738771141) (lf 7674674271766769500168) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783959) (lf 9445561719338782097446) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 9371900836136794882072) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 13154607172) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 972854491231944716) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 7969930297422576746566) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301641) (lf 98967321215016) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 114359611818032) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 108861718052886) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 1026919682631073957) (lf 9371909865326282195008) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15772246155) (lf 1130534362850115672) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 114362363281476) (lf 130307900154029) (lf 130307900154029)) (lf 3539325))) (node (node (node (lf 2751668233) (lf 139651667968076) (lf 2751668233) (lf 2751668233)) (node (lf 1062952877763674252) (lf 1044920335231418382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 9076689871766028861448) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985273) (lf 1044936275599491120) (lf 17248985273) (lf 17248985273))) (node (node (lf 29139004465157) (lf 9371720694350722990108) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703145) (lf 17181139072) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832803997) (lf 7305586271203111387150) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 9445804931310846591046) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 7527082324569524437036) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806492703664571351088) (lf 1130522266074546232) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443547813) (lf 9076626829067826954262) (lf 16443547813) (lf 16443547813)) (lf 3539285)) (node (node (lf 1035923583082487942) (lf 85221278351368) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724033677) (lf 7969633025762309292040) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 127557308317776) (lf 140203773485231) (lf 140203773485231)) (lf 112160387203096)))) (node (node (node (node (lf 872488965) (lf 112160789856286) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 1153006725885853704) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223437) (lf 9127198728) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 6789149506826970382372) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 6641584554839210524696) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1098963531162615828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 9445804897225986129928) (lf 1777753) (lf 1777753)) (node (lf 208914994790460) (lf 7674737348549831868472) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6641530511650192507012) (lf 7895981169550786134046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 1130538757407031332) (lf 2056383) (lf 2056383)) (node (lf 12987084341976450662480) (lf 9445705821332718682126) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3522847)) (node (node (lf 990878240020267148) (lf 9371810776238875213870) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14362927238) (lf 1153059506470518852) (lf 14362927238) (lf 14362927238)) (node (lf 16577781959) (lf 118758262374436) (lf 16577781959) (lf 16577781959)) (lf 3228009))) (node (node (node (lf 13221601413) (lf 112161729380396) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 972862741059141644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972254741) (lf 7305658325498614562824) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 8707836070477622345764) (lf 16443416757) (lf 16443416757))) (node (node (lf 918828892453707908) (lf 7084360455804573614104) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638464533) (lf 1071941933532561430) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 127552744914956) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105599) (lf 8707800059272789360708) (lf 2105599) (lf 2105599))) (node (node (lf 118208171532435) (lf 7896071241543333707806) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 1071947981182058534) (lf 499757) (lf 499757)) (node (lf 876647) (lf 8560181044298291658772) (lf 876647) (lf 876647)) (lf 3506479)) (node (node (lf 10773132750418941878276) (lf 117661435084876) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5436383241) (lf 1130531063778312272) (lf 5436383241) (lf 5436383241)) (node (lf 16040943819) (lf 15838576688) (lf 16040943819) (lf 16040943819)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 1130494775464869902) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470204565) (lf 7674728314962298044424) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365782) (lf 9445624769733565399078) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12013707411) (lf 6420178592157042720796) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 13959913552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 8707745985290935238668) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 9002947965552190685254) (lf 3326211) (lf 3326211))) (node (node (lf 48929945329673) (lf 117659019165736) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 138004279394352) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 129752439291926) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 1368103) (lf 1130480481410842632) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1071984265065775208) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 130855037943876) (lf 130307497500845) (lf 130307497500845)) (lf 3473791))) (node (node (node (lf 756688309476966532) (lf 5829873772398985314328) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189349391) (lf 1130538755930636302) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441748119) (lf 8707800026287440527368) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248887001) (lf 1153029265336860720) (lf 17248887001) (lf 17248887001))) (node (node (lf 86321931657363) (lf 112160655638556) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622761) (lf 90170355744804) (lf 12416622761) (lf 12416622761)) (node (lf 794719) (lf 108861181181966) (lf 794719) (lf 794719)) (node (lf 3162391) (lf 9445705857616602398800) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667668) (lf 117659287601196) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922748) (lf 1130537659237564472) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 8560181045397803286550) (lf 7449944167) (lf 7449944167)) (lf 3391835)) (node (node (lf 26940786663461) (lf 882790748243132424) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 7305577260705321746440) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936173) (lf 127557845188696) (lf 17248936173) (lf 17248936173)) (lf 86871887822876))))) (node (node (node (node (node (lf 155653) (lf 1277980) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 1130517864806744072) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747527) (lf 9445399573259522048008) (lf 7449747527) (lf 7449747527)) (node (lf 17248919785) (lf 129757942218856) (lf 17248919785) (lf 17248919785))) (node (node (lf 92369178402948) (lf 7895909108658213191704) (lf 92369178402948) (lf 92369178402948)) (node (lf 91276186993368266130636814) (lf 1130493676355878932) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118211661586583) (lf 8560262102494514708488) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913526968) (lf 1153035862406725680) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117110136283283) (lf 7896125283639350624284) (lf 117110136283283) (lf 117110136283283)) (node (lf 864792845361676440) (lf 891802896575283236) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1040479) (lf 140747018862606) (lf 1040479) (lf 1040479)) (node (lf 3375389) (lf 8707908156658962727000) (lf 3375389) (lf 3375389))) (node (node (lf 253979) (lf 9371864818334892130348) (lf 253979) (lf 253979)) (node (lf 11953940565911115702276) (lf 1130517868833275972) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927719) (lf 8560262110191096102934) (lf 7449927719) (lf 7449927719)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 738675560435449868) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 118756383326216) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 9445480653445977653284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093899) (lf 7895963151853741735960) (lf 112710479093899) (lf 112710479093899)) (node (lf 1369121227842879528) (lf 1130494776001740822) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332287348761) (lf 7969633027961332547596) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106334) (lf 9445669815625443835960) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7822230220957885309060) (lf 9371729702649489375262) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 1130504672680280102) (lf 2056363) (lf 2056363)) (node (lf 123710025179345) (lf 108861583835156) (lf 123710025179345) (lf 123710025179345)) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 117659824472116) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5973270597) (lf 1044943975603830854) (lf 5973270597) (lf 5973270597)) (node (lf 1621353597059760168) (lf 11140464678) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260781))) (node (node (node (lf 1006706695) (lf 1425454) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 1130533258238197772) (lf 11745468587) (lf 11745468587)) (node (lf 12544308436063486509076) (lf 828737101985349640) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 69826975162455) (lf 9445777891021384646692) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 96217938911367) (lf 139648178307096) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 16845668388) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 6125057699778824273932) (lf 15101272217) (lf 15101272217)) (node (lf 141304358772929) (lf 8560262135479863541828) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 963853893275631750) (lf 6420241649148895789096) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058221) (lf 1153059504457252902) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 8707836061681529323540) (lf 1990885) (lf 1990885)) (lf 3195187)) (node (node (lf 95119098552453) (lf 7822338327135587500096) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352457) (lf 1130537660848177232) (lf 5973352457) (lf 5973352457)) (node (lf 7315742765) (lf 114361557975096) (lf 7315742765) (lf 7315742765)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 882790748645785614) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 9076680864566774104072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001689) (lf 8707908129171172032550) (lf 17249001689) (lf 17249001689))) (node (node (lf 1220629) (lf 9371657643955939688476) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 16846225512) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 8560262104693537964044) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 9002983994349209714758) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 8265105207707556298792) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 135250333057072) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 9076536757075279380502) (lf 16443580645) (lf 16443580645)) (lf 3457357)) (node (node (lf 1324114368224616454) (lf 698140414741495816) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12249124497688531386380) (lf 1130538762373087342) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 118760544075846) (lf 7449927727) (lf 7449927727)) (lf 86871619387416)))) (node (node (node (node (lf 1138821) (lf 139648446742556) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1130531058946473992) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449698319) (lf 7674521149379438624776) (lf 7449698319) (lf 7449698319)) (node (lf 140753462198504) (lf 140753058660456) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13624254603) (lf 6420178589958019465240) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 882790749048438804) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116066455) (lf 8707908112678497615880) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153055660596461752) (lf 1153040260453302320) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 99516071190661) (lf 92369580261406) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 1044925283906158628) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 9445615749340171108366) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 9003074076237361938520) (lf 3490077) (lf 3490077))) (node (node (lf 1269899) (lf 7527082325669036064814) (lf 1269899) (lf 1269899)) (node (lf 116561924366468) (lf 1130531062973005892) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040927463) (lf 9076843001849941131286) (lf 16040927463) (lf 16040927463)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 137998104920076) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309215443) (lf 135249057988616) (lf 16309215443) (lf 16309215443)) (node (lf 7852564565) (lf 1153011673150652452) (lf 7852564565) (lf 7852564565))) (node (node (lf 112711552835717) (lf 7895981166252251250712) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 1130511268676403222) (lf 16308936883) (lf 16308936883)) (node (lf 5973385241) (lf 7231799293808627335180) (lf 5973385241) (lf 5973385241)) (node (lf 9408965512754617893054) (lf 7969885260326791331908) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47830836371475) (lf 105563719991326) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 1130512369261789222) (lf 4362575917) (lf 4362575917)) (node (lf 9445746397716005191888) (lf 135249863294996) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227943)) (node (node (lf 855771350710796430) (lf 9371864822732938641460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047094343) (lf 1130534361642156102) (lf 7047094343) (lf 7047094343)) (node (lf 1908965) (lf 127554489745446) (lf 1908965) (lf 1908965)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 698139315632504846) (lf 15772016811) (lf 15772016811)) (node (lf 117112149942421) (lf 1152996279987863560) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 1153012772662280230) (lf 17114783987) (lf 17114783987))) (node (node (lf 95668115988618) (lf 8265006119719660945432) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447589) (lf 2056240) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 7305658327697637818380) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 9445777908613570691140) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 7527046293573482151976) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 138001863180336) (lf 1564735) (lf 1564735)) (node (lf 133056612319460) (lf 9445831925420820168724) (lf 133056612319460) (lf 133056612319460)) (lf 3211577)) (node (node (lf 99517413499013) (lf 8265096213702441074752) (lf 99517413499013) (lf 99517413499013)) (node (lf 876619) (lf 1044953871208480856) (lf 876619) (lf 876619)) (node (lf 13429720636300764741676) (lf 135252279214136) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3441021))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 1130517865209397262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 8560181037701221892104) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577667257) (lf 882806686598234160) (lf 16577667257) (lf 16577667257))) (node (node (lf 29139004497941) (lf 6641602571436743295004) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 16846323828) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 82472901722126) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 9076843028238220197958) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 7527055302971760164908) (lf 119307280507017) (lf 119307280507017)) (node (lf 11806492703664705601592) (lf 891813891691561016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 7305739397988488773654) (lf 15906676933) (lf 15906676933)) (lf 3539279)) (node (node (lf 127005338427527) (lf 1130493675550572552) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713566560397) (lf 9445363544462503018504) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 135253218738246) (lf 17114718439) (lf 17114718439)) (lf 98966247473176)))) (node (node (node (node (lf 1204363) (lf 98966650126366) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1130537656016338952) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879407022094) (lf 9445408580458776805384) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 140753327947984) (lf 135256305746036) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1155085) (lf 7526983234382605828120) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 972862741596012564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076770979996205891734) (lf 8781713103371979554824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8658002029) (lf 7305793459875714990136) (lf 8658002029) (lf 8658002029))) (node (node (lf 117108525670533) (lf 94568603549726) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 1130534359360454692) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 9445669792535699652622) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 9003074085033454960744) (lf 3440927) (lf 3440927))) (node (node (lf 1279055281468424212) (lf 123156980039726) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1630279) (lf 1130537660042870852) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 107763145932836) (lf 16577847527) (lf 16577847527)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 98967589650476) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 1130512367516958732) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 8560181053094384680996) (lf 16443662517) (lf 16443662517))) (node (node (lf 918828891447050372) (lf 7527055291976643887128) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864371) (lf 972862741730230294) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564384981) (lf 107761535320076) (lf 14564384981) (lf 14564384981)) (node (lf 70927023611969) (lf 9076689904751377694788) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 87421443301511) (lf 123155906297886) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074909) (lf 1044926383417786406) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 7969876226739257507860) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391789)) (node (node (lf 8191210140077751713934) (lf 123158187999296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047012361) (lf 972891879123910736) (lf 7047012361) (lf 7047012361)) (node (lf 7449976939) (lf 13288128560) (lf 7449976939) (lf 7449976939)) (lf 3342709))) (node (node (node (lf 4765048839) (lf 105565196386356) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 16845488142) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307415701) (lf 7969822176946659196936) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 9445615762534310641702) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 9371909843336049639448) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 16845930564) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 7305793435686459179020) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 7822230227550390878248) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 138002668585008) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 114359276273686) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 9371909871923351961676) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128656552321162) (lf 1130537661385048152) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906676941) (lf 118760409858116) (lf 15906676941) (lf 15906676941)) (lf 3359103))) (node (node (node (lf 9740061028098481635332) (lf 123159530176596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709974640019669132) (lf 1130531059349127182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 9445624753240890982408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443580633) (lf 891820483057057840) (lf 16443580633) (lf 16443580633))) (node (node (lf 46731190509573) (lf 95667980976156) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288703129) (lf 17181925504) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 7969669057857863204878) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 9445831952908610863174) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007049) (lf 7822230229749414133804) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624304824) (lf 1130531062167699512) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 7674728322658879438870) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 126455112851590) (lf 137997836484616) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306155323533) (lf 8559928836122088685576) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 129756331606096) (lf 140203773452463) (lf 140203773452463)) (lf 116558433779736)))) (node (node (node (node (lf 1409359877) (lf 116558836432926) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 698136016963354636) (lf 57728186064937) (lf 57728186064937)) (node (lf 794705) (lf 101164197019656) (lf 794705) (lf 794705)) (node (lf 16443662547) (lf 7305658340891777351716) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997285959254020) (lf 92369177608216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189365801) (lf 1130537656821645332) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348821) (lf 9445831918823750402056) (lf 53332287348821) (lf 53332287348821)) (node (lf 70927023792239) (lf 7969885253729721565240) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 7822122132367603810436) (lf 9371720695450234617886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466539) (lf 1153011674963247140) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 82473304375316) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178789)) (node (node (lf 990895282651873428) (lf 7822338317239982850094) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15436669062) (lf 936857584546742342) (lf 15436669062) (lf 15436669062)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 116559775957036) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 1130522263121756172) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327403610133) (lf 8560036922513145774088) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 9076770951952484466724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 1130534358420930582) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384921) (lf 129751768203276) (lf 14564384921) (lf 14564384921)) (node (lf 17249067233) (lf 8781587035567761784900) (lf 17249067233) (lf 17249067233))) (node (node (lf 118208171532423) (lf 9371810767442782191646) (lf 118208171532423) (lf 118208171532423)) (node (lf 499741) (lf 1130534359494672422) (lf 499741) (lf 499741)) (node (lf 942183) (lf 9445624759837960749076) (lf 942183) (lf 942183)) (lf 3178801)) (node (node (lf 10773348927599370633253) (lf 139651667968076) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 7047159877) (lf 1130533262801600592) (lf 7047159877) (lf 7047159877)) (node (lf 16040943787) (lf 16509747248) (lf 16040943787) (lf 16040943787)) (lf 3277175))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 85221681004558) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406084) (lf 7969876220142187741192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896681) (lf 8707800042780114944038) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161191059) (lf 86871887822876) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 16846028880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 7969885229540465754124) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 9076734941847163109446) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846101) (lf 8265006128515753967656) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 138004547862576) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 135249997512726) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 25841275035655) (lf 698136016694919176) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535388872717) (lf 1130534363923857512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 134153572876356) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506559))) (node (node (node (lf 83572078723204) (lf 6198808653873847435288) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941189316623) (lf 1130485979774369812) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 8781587002582412951560) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248886969) (lf 972886377069330480) (lf 17248886969) (lf 17248886969))) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 137999715532836) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 118756785979406) (lf 8523620447) (lf 8523620447)) (node (lf 3211543) (lf 8707908152260916215888) (lf 3211543) (lf 3211543))) (node (node (lf 7969822186296669536392) (lf 139649520484396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441922744) (lf 1130538758749208632) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 9445624760937472376854) (lf 7986815079) (lf 7986815079)) (lf 3440987)) (node (node (lf 31338833174565) (lf 1130511267736879112) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 7674512142180183867400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960209) (lf 129756868477016) (lf 16040960209) (lf 16040960209)) (lf 92369446043676))))) (node (node (node (node (node (lf 90119) (lf 105563585773596) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 972862740790706184) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436399631) (lf 82472499068936) (lf 5436399631) (lf 5436399631)) (node (lf 15906709713) (lf 130857453863016) (lf 15906709713) (lf 15906709713))) (node (node (lf 1006739467) (lf 9371648634557661675544) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 747682760227078164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164759) (lf 8707836055084459556872) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153056760913395896) (lf 1044953867785797680) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 86321931657349) (lf 9371864809538799108124) (lf 86321931657349) (lf 86321931657349)) (node (lf 516157) (lf 1130512369127571492) (lf 516157) (lf 516157)) (node (lf 778271) (lf 9445480641351349747726) (lf 778271) (lf 778271)) (node (lf 3391773) (lf 9076843038133824847960) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 9371900847131911159852) (lf 1286299) (lf 1286299)) (node (lf 125908377247941) (lf 972885282054144068) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 8707836062781040951318) (lf 7986798663) (lf 7986798663)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 1376296) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 1130493675819008012) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 828752495148138532) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 8264898033328603856920) (lf 112711552835723) (lf 112711552835723)) (node (lf 7717953587) (lf 85222217875478) (lf 7717953587) (lf 7717953587)) (node (lf 5973401625) (lf 81373255860236) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099734106302) (lf 8560262128882793775160) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 882796796832153638) (lf 2056347) (lf 2056347)) (node (lf 123709890961617) (lf 118757188632596) (lf 123709890961617) (lf 123709890961617)) (lf 3326245)) (node (node (lf 10551960982613777399822) (lf 139650057355316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047012421) (lf 1130531063107223622) (lf 7047012421) (lf 7047012421)) (node (lf 1908967) (lf 101166210285606) (lf 1908967) (lf 1908967)) (lf 3309933))) (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 1130534357749841932) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530437) (lf 882780298319101960) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086116386390102) (lf 828753594659766310) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 783713206178758790) (lf 7527136356769936703512) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 11141341222) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008925627905638552) (lf 7674584201973245181964) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2105569) (lf 8707836088069808390212) (lf 2105569) (lf 2105569))) (node (node (lf 963857191877664902) (lf 6641602578033813061672) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058205) (lf 101165472088112) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 9002983966861419020308) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 125905692598437) (lf 7896125303430559924288) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094281) (lf 1107999867945271376) (lf 7047094281) (lf 7047094281)) (node (lf 7315693645) (lf 118759604551736) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 2080894) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 891797947900542990) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834291348) (lf 9445615746041636225032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001657) (lf 9003056034351061729318) (lf 17249001657) (lf 17249001657))) (node (node (lf 15944596496403) (lf 6420223628153316507676) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953542185) (lf 15838961772) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 8707836057283482812428) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 9445705852119044259910) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 9371954888128416448552) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019871287591070) (lf 140747891277872) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15638241477) (lf 891795194289455126) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 1324114368627269638) (lf 10402988040) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724082885) (lf 1130538762775740532) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 127556637229126) (lf 8523735087) (lf 8523735087)) (lf 92369177608216)))) (node (node (node (node (lf 1204357) (lf 92369580261406) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 1130533257969762312) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449665551) (lf 7969669054559328321544) (lf 7449665551) (lf 7449665551)) (node (lf 130857723298000) (lf 135255768875116) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 11476787339) (lf 6641539518842936737816) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 891797948303196180) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 9003056017858387312648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 1062977062656868400) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235077) (lf 9371702681051725103134) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 1130531060825522212) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 7969885230639977381902) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 9445795934007196483672) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 105564793733166) (lf 1286173) (lf 1286173)) (node (lf 125358017388676) (lf 1130533261996294212) (lf 125358017388676) (lf 125358017388676)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 882790748511567884) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134419) (lf 140746616209416) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 8560118002699601379364) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552966797) (lf 9371720692151699734552) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308920467) (lf 891797948437413910) (lf 16308920467) (lf 16308920467)) (node (lf 6510288921) (lf 7969669056758351577100) (lf 6510288921) (lf 6510288921)) (node (lf 2105473) (lf 8560181070686570725444) (lf 2105473) (lf 2105473))) (node (node (lf 10256777027746147745798) (lf 112160789856286) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362575901) (lf 936839992360697894) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 738671705970737172) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260711)) (node (node (lf 999886538786652302) (lf 112163071557696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5436399625) (lf 1130537660177088582) (lf 5436399625) (lf 5436399625)) (node (lf 15638241449) (lf 135251071254566) (lf 15638241449) (lf 15638241449)) (lf 3178869))) (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 698140415144149006) (lf 15771984011) (lf 15771984011)) (node (lf 121510599237829) (lf 7231952413996934955016) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880279) (lf 7231952430489609371686) (lf 16577880279) (lf 16577880279))) (node (node (lf 95668115988614) (lf 9371810764144247308312) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973625493) (lf 12349300792) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 7969741114352389636108) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 9445795923012080205892) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301653) (lf 7895981175048344272936) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 108862053597232) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 101165136543766) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 125906229502117) (lf 9371900858127027437632) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 1130531064315183192) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 140749837434936) (lf 15906726093) (lf 15906726093)) (lf 3473789))) (node (node (node (lf 1677795335) (lf 116561923440716) (lf 1677795335) (lf 1677795335)) (node (lf 1062952877763674276) (lf 972862741193359374) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 8707754990291166740488) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985321) (lf 891813885987192880) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405154423310975000) (lf 16510050422) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101304989) (lf 6051207674188580175886) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 9445777909713082318918) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 98967589650476) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705601584) (lf 1130512370469748792) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676901) (lf 7674674279463350894614) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 95668787273862) (lf 747682759421771784) (lf 95668787273862) (lf 95668787273862)) (node (lf 121510062301381) (lf 78074452492296) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 140750776959046) (lf 16040911023) (lf 16040911023)) (lf 1245208)))) (node (node (node (node (lf 80273610948740) (lf 1294366) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999397) (lf 1107970729612066824) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 140753998184566) (lf 1990771) (lf 1990771))) (node (node (lf 24740957888523) (lf 7822131139562495524888) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 1130522263658627092) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 9003074032256896827400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208915800162364) (lf 7674728341350577111096) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 117110136348821) (lf 7084324430306089467934) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 1098968479434702884) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 8707836058382994440206) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 9445831973799331790956) (lf 3473695) (lf 3473695))) (node (node (lf 1279055281468424204) (lf 139649654702126) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 712775) (lf 1107993270875504708) (lf 712775) (lf 712775)) (node (lf 16040911047) (lf 108862657576996) (lf 16040911047) (lf 16040911047)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 1409068) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 936833944040112140) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135158293) (lf 9445471630853560107016) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 9076689887159191650340) (lf 16443547861) (lf 16443547861))) (node (node (lf 918828892453707914) (lf 9371729699350954491928) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412517) (lf 1044920335768289302) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441764505) (lf 108861046964236) (lf 119311441764505) (lf 119311441764505)) (node (lf 8657838145) (lf 9445624786226239815748) (lf 8657838145) (lf 8657838145))) (node (node (lf 118208171548823) (lf 139648580960286) (lf 118208171548823) (lf 118208171548823)) (node (lf 499765) (lf 1130531060959739942) (lf 499765) (lf 499765)) (node (lf 1153045214430691536) (lf 7674737328758622568468) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3457325)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (node (lf 5973352517) (lf 1130522267685158992) (lf 5973352517) (lf 5973352517)) (node (lf 16040960235) (lf 14496235568) (lf 16040960235) (lf 16040960235)) (lf 3162487))) (node (node (node (lf 9597689991) (lf 112162266251316) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 738675560569667598) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206597) (lf 8560117987306438590472) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 7969885243834116915238) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3422740499) (lf 6198817663272125448220) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 13288824902) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 7969876222341210996748) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 8707800060372300988486) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846103) (lf 105564391079976) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341871) (lf 138003205521456) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 118757322850326) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 9371954913417183887446) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 1130538760896692312) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 127556503011396) (lf 15906676909) (lf 15906676909)) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 139652204838996) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763625100) (lf 1071941932995690510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151126) (lf 7969930263337716285448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443580601) (lf 972885277557686320) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 747687708499165220) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 9076473702282449567758) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 105564659515436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 1071957876786708536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 8560172038198548529174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277145)) (node (node (lf 126455515504774) (lf 828747552714588168) (lf 126455515504774) (lf 126455515504774)) (node (lf 130306960629957) (lf 9445372551661757775880) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 135253889826896) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 139648580960286) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 698139315498287116) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223437) (lf 107761266884616) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797121270128132100) (lf 7084306412609045069848) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416622125) (lf 1130538756333289492) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401685) (lf 78074720927756) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893308837950) (lf 8560181064089500958776) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7822230220957885309074) (lf 6641611579735509680158) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466523) (lf 91269867372582) (lf 1466523) (lf 1466523)) (node (lf 1585337444088922200) (lf 7674521155976508391444) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3195173)) (node (node (lf 990895282651873420) (lf 9371864819434403758126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126458200121478) (lf 1130517868967493702) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 1044920335097200652) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 8707610875103090622472) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 9445705833427346587684) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3154370575) (lf 112160387203096) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864341) (lf 1130537656955863062) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 130851279847436) (lf 15101272277) (lf 15101272277)) (node (lf 17249067201) (lf 9002947964452679057476) (lf 17249067201) (lf 17249067201))) (node (node (lf 711652314142883974) (lf 9371864810638310735902) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559221) (lf 1098969578946330662) (lf 12953559221) (lf 12953559221)) (node (lf 1594336947366314084) (lf 8560226080294565445652) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3211569)) (node (node (lf 10773348923201055662084) (lf 117661971955796) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5973254153) (lf 1071971070926241872) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234301610) (lf 17180917808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342711))) (node (node (node (lf 10134610055) (lf 1671244) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 137998239137806) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 8560172030501967134728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896665) (lf 9445669805729839185958) (lf 16577896665) (lf 16577896665))) (node (node (lf 12013723795) (lf 7084261378811794538524) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 14496784472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 8707754992490189996044) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 9445669823322025230406) (lf 3416479) (lf 3416479))) (node (node (lf 48932092846089) (lf 9371810772940340330536) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114341567) (lf 130852286480432) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 140747555733526) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 1324083581899038726) (lf 1130481580922486792) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 59928820162573) (lf 1130534364192292972) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 135253084520516) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 92368171745412) (lf 6346382606463792283672) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026184060967) (lf 10403086356) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415303) (lf 9002947931467330224136) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248755897) (lf 1044943972181000240) (lf 17248755897) (lf 17248755897))) (node (node (lf 117108257235091) (lf 117658213859356) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526441) (lf 828752501791981604) (lf 12953526441) (lf 12953526441)) (node (lf 6510338079) (lf 127552879132686) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 9445777915210640457808) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 7896071249239915102252) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441906360) (lf 891820488761327684) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 8560226081394077073430) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 22542605918217) (lf 891797947497889800) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 7969660047360073564168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936169) (lf 130856380121176) (lf 17248936169) (lf 17248936169)) (lf 94568469331996))))) (node (node (node (node (node (lf 1161938600137375748) (lf 112160655638556) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833174537) (lf 1130522262853320712) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449747471) (lf 7231799291609604079624) (lf 7449747471) (lf 7449747471)) (node (lf 17248919761) (lf 134155988795496) (lf 17248919761) (lf 17248919761))) (node (node (lf 5033271307) (lf 6198817661073102192664) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 1130494775867523092) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653068487) (lf 9076770936559321677832) (lf 135804653068487) (lf 135804653068487)) (node (lf 1108019664322756792) (lf 1062968266563715120) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 99516339658901) (lf 9371900838335818137628) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455200006170) (lf 972867689868099620) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523603999) (lf 1152999578522746894) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9445777919608686968920) (lf 3440925) (lf 3440925))) (node (node (lf 1302683) (lf 9371909854331165917228) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1130522266879852612) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 9445705825730765193238) (lf 7986798631) (lf 7986798631)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 747682759690207244) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430150867) (lf 129751499767816) (lf 14430150867) (lf 14430150867)) (node (lf 7852679253) (lf 972867685371478052) (lf 7852679253) (lf 7852679253))) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 1378164161628233746) (lf 1130504671606538262) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 6510288981) (lf 666609713886167052) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099733975230) (lf 9076770962947600744504) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 17044108140563) (lf 7527082316872943042590) (lf 17044108140563) (lf 17044108140563)) (node (lf 9224227824150015983770) (lf 1130511269750145062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474257) (lf 127553281785876) (lf 141302345474257) (lf 141302345474257)) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 7822338320538517733428) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4765294601) (lf 1130533262130511942) (lf 4765294601) (lf 4765294601)) (node (lf 15638257833) (lf 108862791794726) (lf 15638257833) (lf 15638257833)) (lf 3342701))) (node (node (node (lf 2617319431) (lf 112161863598126) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 1098963530625744908) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530389) (lf 891787497708060680) (lf 119311307530389) (lf 119311307530389)) (node (lf 1684415537856004198) (lf 972868784883105830) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 86871016292486) (lf 7822284261949826400280) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 16845684774) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 7969732107153134878732) (lf 778323) (lf 778323)) (node (lf 2105537) (lf 9445705851019532632132) (lf 2105537) (lf 2105537))) (node (node (lf 963857191810515078) (lf 94569274638376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 138001057775664) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 9445705824631253565460) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 99517145063557) (lf 9371864829330008408128) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047159817) (lf 1130538760359821392) (lf 7047159817) (lf 7047159817)) (node (lf 7315693613) (lf 127555697705016) (lf 7315693613) (lf 7315693613)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 112163071557696) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1130512367651176462) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 7674737322161552801800) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 9445777892120896274470) (lf 16577798361) (lf 16577798361))) (node (node (lf 29139004465171) (lf 6641584557038233780252) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 16846258284) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 9445705820233207054348) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 6641611587432091074604) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 882806692436803640) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 972859988790083606) (lf 15638241445) (lf 15638241445)) (lf 3408207)) (node (node (lf 96218610196615) (lf 16845438984) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082829) (lf 5460866824533992112136) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 129755660517446) (lf 17114718443) (lf 17114718443)) (lf 94568200896536)))) (node (node (node (node (lf 1138823) (lf 94568603549726) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 1071941932593037320) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322848423588385046542) (lf 8559964864919107715080) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140753462198480) (lf 135255903092846) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 13624270987) (lf 86871619387416) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 1130512368053829652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 9076842994153359736840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 1153049056546455600) (lf 2056435) (lf 2056435))) (node (node (lf 117110136316053) (lf 6420241643651337650206) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548443) (lf 1062939682415673380) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 9076689875064563744782) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9445804941206451241048) (lf 3359007) (lf 3359007))) (node (node (lf 10478020865789331144716) (lf 112161863598126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125358554259588) (lf 1071964473856475204) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638257863) (lf 11006246948) (lf 15638257863) (lf 15638257863)) (lf 3228003))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 1130511268005314572) (lf 128105521160357) (lf 128105521160357)) (node (lf 16309182611) (lf 7305649318299359805448) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 9445615761434799013924) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 774704907278172292) (lf 95667712540696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133052988022930) (lf 1130512368188047382) (lf 133052988022930) (lf 133052988022930)) (node (lf 12691792317210438565912) (lf 90169349013516) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8658083937) (lf 8707755023276515573828) (lf 8658083937) (lf 8658083937))) (node (node (lf 87421443301523) (lf 116558836432926) (lf 87421443301523) (lf 87421443301523)) (node (lf 532541) (lf 1130517866820010022) (lf 532541) (lf 532541)) (node (lf 1153045214564942040) (lf 1062930883168043028) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309863)) (node (node (lf 999903581552459926) (lf 116561118134336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047159879) (lf 1107994370387132486) (lf 7047159879) (lf 7047159879)) (node (lf 1908905) (lf 140748629475366) (lf 1908905) (lf 1908905)) (lf 3195253))) (node (node (node (lf 2617434119) (lf 139649654702126) (lf 2617434119) (lf 2617434119)) (node (lf 1053937981860438154) (lf 1130485979371716622) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510599237781) (lf 7305739390291907379208) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783975) (lf 8560118003799113007142) (lf 17114783975) (lf 17114783975))) (node (node (lf 783713206178758790) (lf 7896125281440327368728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 16845832248) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 8707610877302113878028) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 9445804930211334963268) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 95668786282536) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 138001997414448) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 107762206408726) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 810742502202318980) (lf 8265105220901695832128) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13758980235) (lf 1130533263338471512) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 108864805060676) (lf 15906726061) (lf 15906726061)) (lf 3506557))) (node (node (node (lf 1677795333) (lf 123158993305676) (lf 1677795333) (lf 1677795333)) (node (lf 1062944631225090188) (lf 1130522263255973902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426781003799) (lf 9002902895471056437256) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985305) (lf 972878680487821360) (lf 17248985305) (lf 17248985305))) (node (node (lf 46732801155093) (lf 7527046286976412385308) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710483300376) (lf 16846340214) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14832804045) (lf 6789077437138304417806) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 9445795924111591833670) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 7084360466799689891884) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806492703664705568816) (lf 936849887965347896) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547845) (lf 7969822184643240591382) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 126455515512999) (lf 1130494775062216712) (lf 126455515512999) (lf 126455515512999)) (node (lf 130306155323589) (lf 7231763262812585050120) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 118761215164496) (lf 17114718383) (lf 17114718383)) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1130538755527983112) (lf 57727112224777) (lf 57727112224777)) (node (lf 663629) (lf 91268592222216) (lf 663629) (lf 663629)) (node (lf 7986913395) (lf 747687701318516772) (lf 7986913395) (lf 7986913395))) (node (node (lf 42333143932939) (lf 9371657641756916432920) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 1044920335634071572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 9445795890026731372552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915800096828) (lf 8560172056890246201400) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 117110136283269) (lf 7822194193255813709854) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 1130537657895387172) (lf 1564827) (lf 1564827)) (node (lf 70925010280529) (lf 9076770939857856561166) (lf 70925010280529) (lf 70925010280529)) (lf 3490079)) (node (node (lf 846763051944411276) (lf 7527136368864564609070) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15436792007) (lf 1153029267149291588) (lf 15436792007) (lf 15436792007)) (node (lf 16040911015) (lf 114360215797796) (lf 16040911015) (lf 16040911015)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 1130517865075179532) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327403610181) (lf 7231871349203642138632) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547829) (lf 9445624768634053771300) (lf 16443547829) (lf 16443547829))) (node (node (lf 7527046286980775231620) (lf 98966247473176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412501) (lf 1130533258909286422) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272279) (lf 114358605185036) (lf 15101272279) (lf 15101272279)) (node (lf 1729453183866765376) (lf 8560226106682844512324) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 118207768879239) (lf 7527136360068471586846) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094009373) (lf 1130533259983028262) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 7969885233938512265236) (lf 843877) (lf 843877)) (lf 3457327)) (node (node (lf 29140078370853) (lf 116561923440716) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094341) (lf 1044949473161969744) (lf 7047094341) (lf 7047094341)) (node (lf 15906726091) (lf 15570108464) (lf 15906726091) (lf 15906726091)) (lf 3211639))) (node (node (node (lf 10134560903) (lf 116560312827956) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 747682759824424974) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 7305793433487435923464) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323415) (lf 8560181054193896308774) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 6346391615862070296604) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 16845946950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 8560172032700990390284) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 8781587036667273412678) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 112161460944936) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 127553751547952) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 127553416003606) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 698134917183275016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 59928551710733) (lf 1130533264412213352) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 129755526299716) (lf 15906480301) (lf 15906480301)) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 1130534357884059662) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 8560226073697495678984) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443449529) (lf 1044942872669356080) (lf 16443449529) (lf 16443449529))) (node (node (lf 83418980840614172431630340) (lf 105563585773596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973658265) (lf 1130494776941264932) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338135) (lf 107761669537806) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 8707836094666878156880) (lf 3277077) (lf 3277077))) (node (node (lf 972861642219094152) (lf 116559775957036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 1130534360702631992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 7969885235038023893014) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 1384489) (lf 1130504670667014152) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 81372987424776) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960233) (lf 140751448047696) (lf 16040960233) (lf 16040960233)) (lf 139648178307096)))) (node (node (node (node (lf 4630585349) (lf 94569274638376) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 698140415009931276) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206733) (lf 108860778528776) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 8707610890496253411364) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797121271134789636) (lf 7527028270378879615000) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 35737416622121) (lf 10403102742) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603545) (lf 7231763265011608305676) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093889002892771967038) (lf 9076689898154307928120) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 7822230218758660702340) (lf 95668115193886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 137999849750566) (lf 2056371) (lf 2056371)) (node (lf 1585337444088922192) (lf 101165002326036) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3227941)) (node (node (lf 8117414155484147122316) (lf 105565196386356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200121478) (lf 972886381565771846) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841)) (lf 3195245))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 1130531059214909452) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12544308436063486623812) (lf 9002758780282980319240) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543))) (node (node (lf 9961448981879698046982) (lf 116558433779736) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 1130538756467507222) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622493337) (lf 135249326424076) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249067233) (lf 9076734940747651481668) (lf 17249067233) (lf 17249067233))) (node (node (lf 7895918115861830975622) (lf 9371900839435329765406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 1130537658029604902) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 8707800032884510294036) (lf 1892581) (lf 1892581)) (lf 3244337)) (node (node (lf 10773348927599102173188) (lf 139652204838996) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7046995977) (lf 1130534362313244752) (lf 7046995977) (lf 7046995977)) (node (lf 1941613) (lf 107764488110136) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 828747553117241358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9003002018649834406036) (lf 8707745983091911983112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 8707836071577133973542) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161207443) (lf 7526983236581629083676) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 16846094424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 9445624755439914237964) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 8560262136579375169606) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028832560988180) (lf 7896161319033439420456) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819226783) (lf 138004682096688) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 7305649325995941199894) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1324114368627277863) (lf 698139315229851656) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 59928551661581) (lf 1130537662727225452) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 140750642741316) (lf 7449960495) (lf 7449960495)) (lf 3178881))) (node (node (node (lf 756688309476966532) (lf 6420169582758764707864) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060943) (lf 16845537300) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441649815) (lf 9076734907762302648328) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 1107994367903711280) (lf 15638143161) (lf 15638143161))) (node (node (lf 99516339626131) (lf 139648446742556) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 1130504672546062372) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 129751902421006) (lf 778327) (lf 778327)) (node (lf 3326231) (lf 9445804936808404729936) (lf 3326231) (lf 3326231))) (node (node (lf 972878684850651272) (lf 9371810775139363586092) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 1130512371275055172) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8707800033984021921814) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 57727112241189) (lf 1130512367248523272) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 8559955857719852957704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927441) (lf 135254426697816) (lf 16040927441) (lf 16040927441)) (lf 95667980976156))))))
set_option maxRecDepth 524288 in
private def p26741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1604839c5b320e319243c687b68f3f1f0c3cf506f806615947e584c100fd41b612d855907be4162835c727054541a60b79067805e01fa832c565208d1ece398862f0ea61eca823c453208d1d3e3ea874f060d418e1ae86c106f141861019042a0bf05bc017807aa0bb19243de873088cb058c03f446188c21334232505b89e206627eac4dd09ae1232393cfd50e4d1be63e086f88a6f14dc0f150598b66172a82bc0d3025941562c78724a0a715841fbc03907f20e321f5c3f707d6139a828c48109cd413e325854a8c8b1a6c32247bd8ea61ef23c6c7c30f1a14f23dac7c10f6941360239048a0971c1438850498b0e078a823c03d071d41162c481e29f3b16447ce504384f60782820c277019d40fe15882eca07b0d8c28981928f371e6c398503b857a3ef48145039801215bc228838ea06f114c08d503589ae0fea24ac27d03c1124e24984d5092940ce0338f82a06312d4817c427092133162b784511f951e6e3a9879b0b451ee600e801919891bae3be86ea873b166402d839c8de700b47fa40bf817e1cac3dc86f2a05b0034004813ca057002409f50298afe409e02781e2a04b034c0a681e3025a408e39686fd8f521bf2119c23301014086030839aa03f19440a042e1838e045c16ec2e106160b7280ec4e90a1214b27b5c0671ed5406e09a85110921406608484f108bd405e23e8396a02b14f4322878d0f861eda4b7c32f067225ba4b2c6b50d6225920a2c1451a3e05646e2414582ae05746924141828a00440a05013a02640546cd82131b8d405610b821f1b21404e6128c1b042a3052323c7c10f6a191a808c037039d403e1a784fd06f9403617482e511751cd63d58734a01715cc0eb50098896139a0d8c30f061214340d8500781ae04fa802c6c50a653cd679a8284a007008c12e81bca003035c08f4fff85fa3ff636380829ff7045416d4ff9811203227fbc08901893fd604480b29fdb0c9c31082ae9e93061c7a484e6820304047f64ff38b3607d27f8c3591eed3fbe17e80828a6b0c3418a83788a6714d426585329fdb13c41b7419d830a06727f5c2fd06e53fa604480b09fcf062c0c280b08f5f1f0c3d74fe58112031a7f1c24500293f861ac83729fbf1c843d8c7a90f613f76187832104d53f6e01e811a9fb3165c2a54fd7819a1b9223cc0df08f210c238ec71d0f861b9a39fc7b90e7d3f563e0873a9fa7004400980c69fa30f141d589fe9f9f2de415c8a9a9f9b1f2c3b7c7bf0edd3f2e019838e8f8f152c347861f09cd1b763e386dd0f0214727e4c32d06d53f1e7e38fc91b5607e46cd4fc9842208146c64fc79b1e36dc0ff8da29f8b001404e4fc380ae01ea30dc68f0c353f06378871e8c37186c2734fbf8572155401381be9f7b0bb439387c10e913eee06b811a8173144c1b186a8816b02d400580b886fb0df428e4fb983060d4c05e81a49f2f0d347cb4fb78672172434b4fb58a3e0df61b681af8f0a1e1c3ac4193830e06ba091c1810a3a10ec0c9411d823a0034091437b806215c4167822d03a9020e1be830906f50206041800901013ece01e838a9f6310b40088491091e16641cd46d38dce1b4600386d30da13ebe2dc83d29f5b022c1f380b29f4701947d14fab8d1a192c35384d50c453ea628f8fa78d3e3e963e9877e8e031efc3804fa3891616641cf4fa186c21aaa7cfc56507113e7611481f288ab15540de4449889211542734f9b8c721a1a7ccc03d023d3e5e197836c9f2b3e2c3a54f9381ae050a355c68d0d551d363d4874c9f2300fc00a4a77884e139a37ac7c30de929d653b8a7509cd3e3e7c587969f1b15cc01f838c8ebf1df43af4f8b8f861c727c4c47f07313e1e2c7839a8e4b11fc1ce46db8db61c92048c18b01211dd63d487749ef7165430ec59d05210b2616485710c3a18f2387cf7b0e1d3e162ee82949e6f1b7c38a47699e6e1da27c1c59d07353e062cd81f29eff035c09e470b89da1c2a7bec34703353dee3ea877e9ef3044c0808014821b03f408680149eef090c14a419b89e2066a7bac4ef08b93dce2ce839e9ee316740fa4f6f86820de27b6c42708c51bc63dc86f09ecb06147b247658faa1d9237bc7a90ded1e863dc87a09ed716740f947738faa1dca7b4c7050f011b7e36f87688e671f243994f679e5a1e027b2c34103393d8e19f8f549e3b13cc78e46a58d1a1a927b0c1870316031a7afc24305213d7637087ce9eb7024c2df8f549eb3045c1c384649e471f4c3e242f385e63c8a7abc0a903393d5612182709ea7015403e800b018d3d4679d836a9e9f1d5c382c7c90e093d360e0834304d53d2e06181b09e93037c0d74475884a11d27a3c0ab039609ca7a2c0e30c4a117a7a1c5951e8301941cd4f3f84860d0c1934f3d8302064a79dcf2d0ead3ce61a2810706dd1e2e0ce8199068a047a3adc56f071d03363e087268197032c00780cc8dc71b8c3ad46cf8d9e1e2c29e4f359e6a1a7a79bc7ab0fb13cd63ec87378f561cda799c0d700293cc60c381b09e5f109c22f4f2d8f921f1a795c7551e531f543874f278fb61c5e3c387168fa71f543e94f25812609c2791c33d06e53c861a1826c9e3f0db43e987d50ea93c760c280ad0e170d1c0ce46e18dc21c2a1b8c4f90a3d066e0c2810903350dbe0c2819a860b0dc4182836e9e37060419681929e33060c27e834f03453c5e2de832109cd) (q (ReplayFast.packedGroup 6 0x46b47ae818ea2a713a48a951af86820dda8d6c5c90d3146ae2d7823e87c70f241f151a9898614ba3b7c76f0881469e2ea91a58b9e152a8d1c3510d39458e3639162a3430cd43168694a33f135c1ff519d8ad60e3a8cdcf3b0d2d0f861e483e0a333043c22f51978ade0e328cac59703dd464e276836ea32317bc1b08291231f017c14a518d885203828c5c70d0ee1462613591878ada07528c2c33b0b7e1a5a8c1c1c105b1460619f915ea2ff109c247517d8c4a0b6a8bdc6c722dd45e617f87c2a2ef142425c852ea2eb0f24208517381c60b6a8b8c05f002945be17f80829e6f1b1c1bc476b8f9e1d4c28c4767845a453a38ccf3708211a862cc8396834f02f428285e508221d9c3b586df0e861c643ec81a708de1a823b4c50307921da28b6c5e50d3d45ae0758f3c8ed31a7c3b48410a2d30c6c13651678a16455a8b2c11506dd458e17a8082a2c3142425b852ea2bf0d641bc515d86b20a528adc4ed214d45663649156a2a714248a95157897a4556274852ea2a712c429751518ec61c228a7c03100fd45362cc9076a2970f4c2735149807a1f528a3c03b039d45162b381d09ecb13b47b2514383a2073c29f800903e14506276819ca27f01941cc513d8abe43ea89dc7e9017a1f8a89cc567226f00c40e95135841a43ea899d10305763e52898c04300e53cce02e8f32855f16240f040d981b20aba71dc05f1c7544be03090909c33159c01f8e18a25b15cc84b512b819a078a894c03703a5449e15c81b8a22f15cc88b5125841e157415f80730e3a06fa886c03b2219448e2888f30a24300240ea42ef86d20bba88fc00903a5447603181f2a23700e41c545bb8aaa43ea1c8c573007e0e42127c5bb049d446623f8f72a22f00fc1c7511588f611dc27346f78dee06fa889c4531f6544462b29096a0c300f483050978072425a887c22521c112562c18494a21b08bc2b3910b859a0752884c0671f0d440e15d9102a20f01947c351058b1e4082881c55d037d44061e685bc9f2b3e5417646f78dee03da87fc59d03e143f602c807e9f8705ac7e150fb8046095c0de402980520ae40df50f988fe3e4a264c4410ede132287bc57103a943d62658490a1e714fc1cd50f18a7e074a877c3431ea943b609880e0a1d7424430650e98462439e02c90e0a1cb159c0e950e38c721182870c59103e5437e2b981d4a1bb049c36650db862a09c286cc57303a5435e02b816900f1435601881cea1a7016c03e50d19f7e433e7c587970b451bde37b8720a19b00cc03e50cb85c605e2864c57f04160782863c013028543162eb860c9c770a346b1c59703e9113e6b1846b1c75111e2278446a1871474860c7430f0142fe125854a9c6b11b43244d5f9c6a357a85ec35b06f142ee31c845aa1731c1478d5081809e420285bc35906ed42d61b190b38a263cc2858c10301c142be01990ad8aca0e32855c57f0b1238ca854c0cd03b9429e1a0836ea14b0d6c0d54e3b88e238ea6b1cd6108d2358a716c2a901c13896115805900f93866260838e8f771eec7168e19040a3892851c4f3033138d6235846d1c69428628681aca13f034c01080850da1418622c875a9f27016c1cc4f5980b61e4a7abc41b10593d2e28981b29e2f0f3c0484b0396062c142734e29809a09ec2bf81e09c3b16541cf4e178f2a168a3eac56b071916b62d686670ce6188c2a547c98a1a3cc23e1c6c901051f0627681988f7f135422f47bb8f7638a41008e1c8f77082410d8e168f57153c2d147a98dee001a3c9c58f073d1e4602a839a8f1706143c5478f8d223c5a3c3c0631f251e1602190608a6f013c29b477d89de3d620d2c18303491dee2798f56832b06040ca418f8302063a0c8c1810321069e0c181a68347060c0d1475d86be3d2a38cc75d0e311c363ae870c8ea71e1c3c246d98ea61b6236bc77d0dad1d8e3d587628e8f1efc3a347438f921d0a183c7c9060d1d163ea87448dab1ea436a47798f521eea153c7c3054d1bbe3e186ee8d9b1f04366453d8f2614f23bbc7910a791d463c7853c89931dec26447458eee13223a1c77909910c1e3a88306854f1d0c15346d58e8a0a9a003c6d5000d1b3636680068daf1b5c00346d98db2001a82dc18520b542762ca8396a03b12c480e423382e608ca822c0532089400e2ad90029f7314147dc4fbf842a3efa7c4c0651f111c9603287248e17061438540e183120382311c68f0c451a8e34686a28d4f1a3435346a98d1a1aa20cbc185032d06660c28198833f06140cf45bd8d2216f20d6c187035906ce0c381b28357061c0d5509b86761a5284cc0631f013e760318f9c81731a3405c4f7180ce3dc284bc3f1071941fe213848c8c3304bc00a42758c321962137c26f061a09d2811c04f20fe408c81450958da21e5a849c05b212316541cd439d88fa0e721fbc56b07ed423e2cb81f28e631d4c398508184124202846c4cd09191bfe30b84710dfd40ee0a1801301913e862878fa09f5313ec7d447bd841240ea37fc12d0c921ef437f508b80f2422600580c8a10f166c0f750178b32405a3b6c7c90ed9421615880f68c37186c273908381be10c2804c0671ee5115e22b9008a10315fc0f150618afe418283fc0d3029e04b2833c16d20cd41f67eb8072a0a3121c828505580ca4152223c44709cd40960279024a0f713bc22f50798b1e41de02d839aa0eb) (ReplayFast.packedGroup 6 0x47d406280e513ca1d7c0198ad109a613940198401005e00c412d83df11de2a1254cc59723da07c2542c30f063a424454683a5152e19cc16f8a8491df4244477894b95aa0e9457048ef806600c40178673030a23bc18784d3063a138416f846312e203d44c0475f89ca134c4eb8033006200bc2008a2d14821d7c51e894b0bfe0f643398a1d145a134c2708a3908ba10e44c0494b943a288c516830f09a60c742708a4705be118c57a475fa1220e9451840e5944203148fa875f129603941d98f6114e10396024825b002e02141d983a7171200fc01e8b0b152e083c801871b0e3e1c8c36686f10dd6026c07280729297424412d8ba3043a252c394873d054609dc9008a651c52358c594494b89ca062426d84d309c2062c7c5900316063e44475c3bf16f91d7e12d80c523ea005c187832104e213940c284d3063a1d7c0da855b041e43ec38d87230dd62a6458d83ff1296012403983a7075a2e045e0803d05be2a4415f88eb12e2025c07286cc9297139426983ff041e156c87d87230dd61c7c378871b04b6005c187832104e2252c0398017030a20e43fe83dd07b2025c01e86cd01ca2a424a5c005008602741ee894a963717fc0624a99953217fc12d830f064209c427284d307fe20e258acb1517360f0c5cf4b15875a0ec45d94a99802e41b401e83dd07aa083c2ad90fb0e461bac7cf84510bfe2a445d9815922620ec44a5ca69225e2e6a3afc0c504b647d400b830f064209c4272818909a6062c82b875f03ee252c7c8803b038e08bc2008a8515320f7c5b38b251516055c02380730dca0334824865b17292a660c288ef12e2134c2708a9901ea2604339845c95332a2c33983bd15252a1626984e508020614270846320da25c447789810c5a03d454c494b80d608d433a8a8516291d7e82b825b00d60314187832104e21394269875f23f617fc1ff8d9707ba252a542c6930bfa2c6a3afc25b018a47d4187832104e213940c484d309c2062c7c8803b0ace45142008b970ebe074423191f104062c945428b3d07be10f44c051f1929641b62ff83d88ebf096c5908b6704061d7a5cbc25b061e0c5c18e82e304320b6c4a5866d07be0dd45cb83691291415e12d830f064209c48368219103e0894062825b0bfe415a836d06d044a08a457e506d818a162c0f95057861e0c8413884e509a60ffc6cb8b0f87ba20e257ac43d057e25ca513cf8b0e7903161908317018a25ae7b082948707167481040c587060314560472789fa4762062c0c507061c9c0fb91fb041e08440f8859114111c9e393838315d22904801871f0e7e1e940c58187019e2942393c0c523ea0e0c5748a41002e288c4eb855b041e06f438d80cd0e4e289c02384948e4f1c9c51e859103e91c9e1d98f7114611566022814b20ad031651084d309ca47d40198401061e0c84138838315d229040c581870ab21c9c801871f0f421cfc83687a5018a298a3d2c27f05451c9e019818b030e2c041ef896b04fe031452a4559806607dc2ac8b0107be25ac13e872715e915660fb8033042207e441c83df17121564592475f87be252a1c1c38315d115662c881f08707134c272818b03123e4420091f5007600c400b830f064209c41c18559145a275c50e875f144e07c42c891f08ebf080c58745598316061c12d855907be25ac39380cf24051c9e4b584db062e07c42cd86ab0bca260a2acc25b13f2156459281f10b3a16445be83b31711156613e820312850e0e01d8031031606247c8801703ee071c8f9825b070627e42ac8b250b0709f42c1804705461c9c0f04559831606247c8822517120ecc7b88b7c8707096c0c283df0ab241b44b588ef12e21e9413e875f070603d454289df044a0efc54b51f383ee00ec018818b03123e4400b8a2d13ae28745878a27044a47c68f88a3c961f062c0c3827d0b06011c0f0872f0dd60ef451c80cf143610348988a3102963e2450f4a41961e47cc5204b0f84ae096c5875203a40609fc13d8b38a407139426d84d309c2295c13e8a74a403062c0c380cea3ff2c9413d8a62a3fb0d3c1b543d9a3fa0f741ec8a2ca3fb28d41ef8b80a3f747ec0fc820f13d947ee57a820313d147e68fc8211040a2bd28fccb0b03f22cca29cc5390b4547de2ff8b88a3eb06240c58014a3e7096451151f1831606247c88a2d00620efc4eb41d1859e07428f7c099032947b62f6839a8ba717342e9854aa2a3106404c819522a20f8a8f5c56b0ad2116a2dcc6910b72139a871c11721c547a609c813b0029479e27d81810e85479627b84fb13a1478e28881350359478628881350325477e7b4851ea3bb15bc830838f23b702a40cf51d9834a4716387851c9da712d48e24eb789f613f449d4c779d6e31dc1d38ed2a3af0e841dc8c4ea3ab0ee41db8c90a3a73b0463283c51d9516de2db83d2a3a3109424f84409c3f30c471f820b1c3d473e1b082978ca2143c3534293852e0c5414951cd8212416a8dcc3452371472e3b58fb6a39310943a251c78d7e1aa62f786a8a38b042422e46a986c21aa28e1c4ed1e714706362852ea37f0d641a082ff0d920dda8d7c2ff235d1f2e02f81ec8edf1dbc3e551bd86ae141c34f51bb8a1614ba8dcc107032d46de2b681d2a2fb038c8be51b586b20bca7c2c0631efd1c5e05d8f84850b1c5c14251b385ea0dda39cc56d03a11c5e38b8738a363))) (q (q (ReplayFast.packedGroup 6 0x1ea407b409f9ec22942012c09f018a00941ec81f087b723bc1ed83a507762e7a477cb7d17120ebc5c243db87b62e8a1ecc56b00662a4a0f8c8ef004a47d41ec81f1159229545108ad104ae2e5c38f873f1296424430e8ae90f4a294252ac031158123be01291f500620f64564821115811e464a58ad087b70e8c5e543d995c207c6477809f813e07c42cb81f3004a027c1ec8ac906420624187818b044e088c1358791002a365c5b7830f063a00bc54882d7057220ca1ecc4e509a6009404f80cf07fa2b241908189061e061418e818b14420f6c1158227044609ac00a802f00ee0b5c1ec83b701362a2c3fe87e701d620ca1eccb891616095c1ec43db804a033c1ed8a55151b0eac1db8b7c94ab027c54c81f087b7031427284d3004a033c1fe81f10bee2b24510832103120c3c0c58b8907b60054018826b1616095c41c41f195b2009404f81f1019e3e0c52a83a1076e2e8a52acb3916f9292e01891f4943f28f412b8b0a8f2328d412b8d968137026c51641f186420c5c04f8591004a08ac0f882950f22253656c8ad508062ba23a0cac1041a2b3204fc94d013e25343a0912f15a9286e27284db09a6138451882571605253656c8025159203144a692030bee25ac06783b723fd25ae538827b1665253656c831706420a3c01291f509ca134c01983fd082e211a3a0c74115b21014528474195b2009404f8a55019e0eac1d08b88819f06240c580330029027e19083171435026e12b8b00804b0c8418b818b030e287c57a809f17361d045de80250522033c2068a68804b287c04f8a0115ea2e6c024809b159228d40128afd06420624187818b1f2225ac1358d9704ae25341148a4b002a00f45464a4b96de2a44525871d8e3a449a4a6cd9704ae2e6c7c884db09c22f047ce8f81092e2ac45e2847112992f066cb8257061e0c745b78b150ce62f0416c82bb128925ae50f802515ea2bf42c8874106420c5c112896b03e13e460c4818b041e365c7c88a8d874e2e0204fc417013d026e0c4818b01363e444fc49fd8dde027204fc09f15ea27f43a08403141d1d060628025143e2bd42fb8afc813f03145648025143e2bd457e84e50312136c26984e103160eb41dc8b1514622df48328f91151a2c0c1078257013e1d042fb8ba88e83062c0c387a505464104532409f80321cf43a086ef1f161bac04e809f0372001407580729673100c5c74afd94122edc1d68ba295eb00947c38ae0950319a42484a578ac20c7427085b50a9619d4334862294ab17dc0624a4b9522055c5b74a47808e41f424a4a23977a0ee45c74a1f804a23bc57041718312061401d82cd02e2046250ecb391652103452b4a1b852248024fcc019003e28b24ebc20f04322bf24b3cfc10139239647283b1074e2e12472cb7d077a2e7a04dc01d0032288a012c0c5004a17ec04d47b9a12216ec1df83b323e116ee4fe83a513f1026e06280250b6a2b241908189061e062c369856b1f2209ac04d89d713d2280412b8023042216ec1d5871f13fa1bc489789db15ea0f542ed409b861e0c840c581890da63e4413580251592061c1e3821d078a0ecc5d98a350f72365c5cd82570b7644bc70e871b0e4629a423f86eb101e02140218ab121ba44c2012c1890316009404d8f910da71b4c1df83c517011b4e50083b713f1026e0128ac90316061c04d89d7141e27a412b82110b761c7c39f87a5054641044ed409b8312062c1e3821d077e0f141d98b81176628d43dc8bbd1b2e2e6c12b85bb0e3e1c8c39f86eb054609f45969119002a2ac401e80e51521009656480c506420c3c012826b0da60f1c1df83b3013628e45118a2d146200742b583ef22920e2430e8a1d08a2286c5238043224a05240a58a1e8137277c574861d043a259c04d8b0711ca29b24b3cb0111ca298a04dc61d043a0c3c18e856b15ba0fbc01e838908a20b7c04d8a811496239612b85bb144e1e9204dc321062e187414a8019043a167c0c2809b04ae2954042804304fe239404c898b21fe03ac8f948e5a0da239204dc019043a42543778f8b172e2954042804304fe026c4b390ff81ce1b4284ac0190dce1cf407287a50546293488c920293bf087427284db09a613845818ba90aaa16ec2bc90ce8da7009456489d7141e27a42bc85550422433c2dd402595920c840c4831703163e4436989d7141e27e42bc83a5077627f4502861d13b60a5401281f7040a43fc4f640258316062400a803b13be02147c889f9004a154c7c489e30096034c84a85a2a3ef026441846d3831606247c88ac9078e08741df83b3170a28b45be8019002a00ec545861d14c602140218f891552039406986d28c3b0c8418b818b030e033c30e9020a3e71b9c03951f1a1222df2836cf830471415e59e8aa8943f2cf450f4d6393fa283c2018a00972f08442dd4b958b6a3f625b3c1ff15f12cf60c4818708fe04fa58dc1cb04d52b762b58a9387de0e32542c40d14b51d7e3af8b4c930315142ed48ef8c0a03123afcb51080a296a38ec71d00e503160628ac887b30f6c41c40c5818a2b92072c045029601ca062d1f5061e0c8413880c501ca23bc54284e109a600cc017845d09ca10043af825b07b20f7c4c08add15260e8c8488a8c95bb10e456e43d98066096c5c28b1b07b220e258dd09116fa0ebc8fb4af5810a0272542c0e513c923be187832104e2) (ReplayFast.packedGroup 6 0x94450d845303a6075c11682da8f0b015452886e507fa1d7c02c80570082033c57283a507562e045968ab10ad63f2c1fb8e2908a628d4394909f15211d7e02a875e87fb0ff457283d90f211b961fe8ae085330a645a8461d813627922afc321061e20c4410823104d5145e5a68b5d00aa2a121fec5a515ca17dc302809b07fa0094201802d1ac50ff6572800907fa100e0c2818b015e175c05843fd95ca17dc18b84e50c0a026c19084d313ca015402c828f0a2e40dc1fe9203108e100c20b8bbc8a2f002418e84e1198a1f543dc85d281372b9418e84e10136145c37287850c3a1644302855f0faa46742e984510f73199c311461d95ca026c2fb861c8f0b239456e8b148c3b2b9428b86e50f0a0c8418b82910c3a100e0c380cb14ea100c2068b9a8f0b2ea41d383ad171e2b745de46e59592145c04d8ae5170a1b9401280610bee480c18b8321051e210a372c09b220a2b9404d85f715ca0fdc30e8a2315b20ee42038a628da7017c7f2461d95ca181404d451795ca026c28b861d0c0a253230ec09b0bee2b922afc55f074e0ee45cd455f96fa0eb45c040298abe00a22dac5b50fd603b440045b581ea03bc3f0451780123e1c04dc06b019e2b94190831701360fdc2da8ae107660efc3698ad116fa145c0048017006a1ee45458b8f0c3a0a543728a471ee22c92372c1490296415a2d8c0370029145e50e8ae482e300247b0409b95ca026c01280090a2e16c40b88ba28b630ecc1e28b9b077e15845be4517804a002457a8517076605c60b883ad176d145e5d18a31078a2e6c2fd89de82e30ecc1d38add1711026e012806b019e2b94033806102e208e404d882d144d026e035802500ce05c411c831700c20c841478009019e2b942fd8add01362ccc1df8b248137026c5ec83bf171d026e7ee86e50502250c2da809b077e287a0b8c02500c2019c032804100d62b9428b823d0b6215840b885b596920efc5ab4171819e2b942b089f90dca16d41df8ad1164a2aa40b8878515161cbc37580e48b6b27e455a8b3312d62e241de85b48dcb29c41df8a628b6301ac01280670a2e08f40308065008200242d886e514e20f1453446e580d6033c57288ef078a1b4c1e38ab1146a2cb48ce8bb3003209ec22990a915221b9407248ef947a2ad4599896b176e00641e185b5a1522f2c372817101ca2a5a2d8cb57078a2d4228bc02500c2033c2d88b570b6a145c51345b595ca0efc2b08b488b63009418b80610642019c14780cf0a2e480c410456187de3e3228bc0cf15ca17ec4164299965a09ec53440cf95ca07dc28b80cf14aa158414c802500ce07dc28b80cf0ac20a640128a5500be16c410e8a71174610342028bd90bf62eda2d8c517019e29540fb85610532009402f8b4d14b610342028b5d0bf62d422b0c56116ae085c57c4561843a083c58540cf819e279228bc5f7019e27942b0851716ba08645ba4517819e07dc28b829913ca158401288ef00ce16d402f840d0b6116d65a6821916d516c652f821914b5158633485b10a2e07dc2b08299004a00240ea80cf13ca164447782cf221a163c26984e10cfe117c8ce88e48b63145c0fb8299004a0024872856103aa0c7427085b5059e16c22dac1f70ac2145c14c80250012075406789e506420c5c18e84e111de017c0f782950b6a152c319862291df27544778b1c93ab080c1038b448b63188c8d24299806e0a6228bc0cf0f5216c44f889e9041a27d47ce80cf041a27d433d8a1913c6136c18b84d309c219fc3348491140a2854353846d0c0a17dc500852b141e145c34d89d48b63033c3d485b115f2275c33f8b070c0a0f0c6cb45b183ee084c1078b451496293433d85b0949b0c8418b9087231e3e022d8ca4b16ca2d747ce8aa50b22158418e84e116c6442433a85810d362d345b0862308e2185c2ae85b09497164452b45b1a02a16c42a547a9a3f62c7457c81fd13e11d0601e8a92853315b413481d2819f0a645628059019e2b2452587408533033c56682011591033e0fb84db09c23f040b981690f520a647c080cf092243847b983da943b0fcc7f342999f8205a40b984db09c20a6450e8a811eb128763d48a4b16cd0a663d48f611f822a640b484db09c205cc14c47a99f8205a40b9805500b2016c54c84db09c20a662478321062e1ea43348299149a28745368a65175e2ea45cf828108da2642536c31709b61aac574840d14da11ac4c885e5138129365268aad081a2ae2820c009005a00925b3d1f916ae2d9c58e5037804a015402d875e9f8307dc04046f78aba0afc37b4f918cfe0b6a7c1c20304f605448988fd703b92f16190830f030a062c05880b5006e09b25e0c02d00f92e160c4818b00ce00525b7c4e5030a134c0c580b5015e00e41fd4b39859a117a590c4b9072d2c0e28381a496030cec34b4afd9e560daa57acb5707662d32568c3bf078e2e1253ac403080e10145d4440389ca136c26984e114d229d42018a64956712940948ab295332b24570820515892a4e0c48185206d295652a8b1d043a2cca52ac20304162d5a416c5f9061e0c5c52a882d15e20de435a882694ab17e426d84d30a61289e0c3880d09ca0c8426d831709a6138414a8821017a296c5348a752406100c0338a6494432e5c51382a2929709ec4a148ef84322c823d4c58b14ad07c613e906b092903de100894e818b)) (q (ReplayFast.packedGroup 6 0x168a909c1152419484616c856d1711483e3e98a1ca0db042c836520d89663cba905c05500f13cee79d836c9c93085472451ad8e1a46b284fc5e7213d48268b68c1b1b4a082c6e35207824a057a714c0a11c5200527a7cf4f06d51e663d08798a40b0cb4901c0ed1e79480602a8059051d38ae6258e4b03fa38aa8d2c343058646928b2c343039645928ffc35b06ed47ee26b80a1012130de1008c36a3f310ac3268633171d447688e8b5d035547d625d8492a3e30e9463351ef9882312c1028c90a3bb0e0476351db9896015468351ad8fa21a628d2c265064d467e0c9805d1e6146661a18111014e065a8cac079231a00bc0cb518f89aa064a7fccff9035546360168078a307015c09e517d805a01ea87fd0ff188145c68b88213040e36328b8cc1703f630528b6d16d0412081c612516d9b56087c60b516b858e0c9a845c055211539467288c410426388a8b4c05702854596016826a91d707344755151a32a421c352514986b60dca89cc05903e53fce11f823700b23fca893c02f05b941be1b0906e9e7f0d7c79f4aad8baa2ab2892c0a704d52c762788b1c87bb0f7434b5119a10e3dc40f68063092543fe61a81ff19213f7e7ef862ea1bb0aa406b82d6a1b30cbc34a50c9810230b2859c63f1439427e2e69100a12b18e408782dca0fb0704137506f8be617c45b547858c6e072416e40b98172179c3c2506d838e0b72835c31504e5415e2ee863f0d55413e281916ca087015402e8176a0833dac249503b8b5e184281bc5af0c15405612183610bde20b4272859b1ebd1c5e8de87171605402e7ae8a709ff7132c8cf4fe78686073431b82d89fbb17743064619826618627e0c05500f92d9e0568b669f570d8c05d90b29f4b18945454fa1825e46327c2c60b0c22175c2104f838b5e070411b4f7782fe05e402b807c9ee712d421390189e9706241548f3e9737030c5cd4ed38222476a714c23700b208fa6b1c1cb1fd133ce798808916592f661a185d5039a09ca5e5c0ff022200525decf4f06d92ede52d846097670d147fd4baf879e2cb25d4cf970eaa2e8e7948fb8973f0c6c18682d89737030400a4b8f8556188a5c4c2d905b600ec0e94b85855618cc7d54b818ca23e825bec2a900292dd670582151b412dbe31b868296d73cfc155854a850b3ee41a9828496cf13cc0cf4b6583ce030c14944e585222d7414a44d389a613945b783fe96af0dbc5ab819c96c742fc1934b61806e43925aec05f03e52d5e01a80b296a306741b780351fe92d361b08f7696930aac1934ac5958a0b7a5a2c327167b091c2a54b3386c63cc4596808d011209c2596c1931e6201740644b298a260d8c4ea81931e62194402e903a964b0b0c19346ab8a260d8c3554b1d822a067a58ac5f30a95287e2788a1e9617091c8804b078dc60daa57cc34f03492bd61a380ad04e12ba62f8910095c317bc3054ad9848e16f2531c34514c52b56087846095a3072411f4ac984863c82182c2eb06092b1618d82729573189c3c64ab58a7e1962559c5e90c152ac61a2836e955b0d0c0e68aa9848609b22f4c5e90bda152a552c0272249100e1118402948f080c5234a93808e3e0a548c33722a128162b78a0488eb13dc23a40cf8aba033a2ddc4271da50f8e20c83e281cb006c0724299853216ea546c33322d52a2e1a19182950b009c8934a81809a410a3dec14d0f7929d619b91ee943b141c50e496b898225aa538c33b032929b602d8bc0855f014c1574a6980ca2cf20e8c57103a105960b28f8494cb0ce48d64a6389e2459252fc2051c511dee0c2877a8ebb061c3ae43f58ada0fd252dc03f21b1295e1189138949b00fc8054a4b86b6478251ac3610be607a47af4a318a1a12fc2974a279f1a288e1fb826a943f0dbc0ce80891ef1044e089819e943b0d5c34e4a1b86761c147968f3d22fa426a50cc0ed142b0cec79e4a0f89d6107c2954a05871213cc8ee4a018d6613ec28e423583ce08dc11a85f700aa0a4a4fcc4f70a3927d62f789e98d7202e24f1ca3b1472139a062c085004203124efc5010252068a4ebc51d1f4a1a7223ac49b08e9275628983630d4d25ae26584d5129b18e48cc48ef85220a54044917091d70d0c8b482d891cb0d0c17c81c122d2460a425c46919e520b61b085ef0d491ee628286a70d460d2c2ee871903491e46327904e8f0b0d8c28980b90d4e17ac827475f80b201ea372c1c1047d18761b18f4a87eb00dc13481d687d30fa41fa84e68b63011c864455f80b208ac837451780ae035c0b18142880701647c043db8312062c2d84299876623aa067c2bf037d027e004839a8137026c4f2809f019e2b9419083170806009402d805900aa0a3c28b855f07b60a645ab43db819e027c2018025062e01641908055051e157c28b805b15ca25ac14cc3db07b20a641d583c1173d157e02d84db09c2015c24781871042212c408807515661fa228bc403004a016c26d84e1013e015c247831700b20c8402a828f019e2b942fb85172406157c11888208a2f016c28b455f804a016c02a831700b20c8414792030abe212c1ca8a1a88072b948208402813f187404f805b208247d21fec07b00fa05cc11b409f813627941fe86e515aa2b64202809e8dcb0ff482086e5019e2b94187831d00b201543af878516522e6c5328e2904f61cac39f8a8d054615ac6628fcb07ee) (ReplayFast.packedGroup 6 0x13a42588f2ea5f313ec19783510a3e1dfc3c087890fa63cb437191a30d2a0dac31f862505c61a1a97bc3610d4947fe2c78396a24302f438c476fa34218b43b7506d86663cf20f7c1ef03da14fc89047b78f6e19227c1c2f91f050bde17b906c9f430d048ff40fd81fa3e82574c24b15d1413e1aa904e946313a451840cf804e033a932c2ad24c94bd6190809b0b7e0c3c13852f3803a365a0d3c357034d16b62d485ac8dff014c37f52f1868a2f2c5be82dea1db0cb4876525f8312497a7d3c4fb1f4e1472977c351069a2652641c4ad094e228262dceab18ea316c1db8c82a5db0ce434a52eb866e06525dbc10f0c722edc84a52e989760e7a84ac2fb21294b9e53a8974a1db3d3c0ca4e4d81f643b261bcc371c9a080c6264c37843230da4a0c4fb09fa13dc4a052e589f613f440e4f5d9eba3eda792c34f13bd286e50d8a7106363c927e4c34f1f914b8e7db8836a5c31e0428f52df801e002405752dd8b3a152a96dc4ad11594b6601c838c849b09342de52d78556498a4e4c9c91d0a312410f8e6e8aeb18dc2ba4ac5958a0e2a2bac1cd0ae94b1675592c4a5ab13ec7da52c598b64b1464152d380ca06b2968c3371e794a2694487daa59f0c4c18482d8a59b004c00680b28237036c08d4d63868609b46b18270a5970d447d4521da43a3fa2964c4ad0fe94b1e18d84e4a497043c9254b1d868a2c72154c4290551368e60c8db70416368a761c32d03293aae7558ec3074e3b7a962c3a518d13aae1d983bf1d554b0e25692c1894e1fca95fc41d10e14af690e8ff4a5771fbc25488688feb12843fa50ed885a43b295cc59d0ba53a967db880e98a73e341c48fb30ade0b724e4c9c90432086c64149c998a6087475245638ac6159c16c411182220e2a464c565071d231e46488c709462722464c4a90936232279dc3511e752b1601f8ac4a56f0d4c4ca52b58fc612a440d49d789f6275a088c345022200e40cb52b38ce20b7a958c34516fa2f2c16d52af865e47f2956c34b024a4712858c80f0ff229d440c42a9855242c2876c2a921d9260629f8980a557296c23142d59f1a0b5294cc2cd25310b5622e82d508b53bd635583631f46064a5a2c34316893b463828a7498eb3b4477a83b318e94aa62b58388a54f3f1c952c05b254700c403e470f8e1e068a8e2c4fd238a068a592c0311f810b2e1658b24958b0d0c01c803d15894a867138816a53f0c6c18682dea53b151c218529b8ee611ca945c847053a20e24a4d28b12914a667c682cf08c14a5e5be8326a5131d4c28f4949908a4a2494789489e770cbc79d90d89023204440b829f1019389e407829d10213346668825d1c4d4a5627e834f2527147c38781a4855f0814157529186a61c9a947c29b104d476627e834f23b14a361758824a5174a2c41882a1104111ce27b8472a18f003c863528b853a0a7c40f5289853620da91bc01100120482892c631246d0436260810d02fd057e094815f13bd3fb68089147032d16ee27885ba87f729340eb856d07f502360468fec8f0b0be43c241c383864492082c0a7020a065a943c363052e050a127c00b049d4a160b48192a507002c00480c6a503035c0d5527f8ad218f20ccc4f3020a066293ec13700aa05f25b3c34716cd392e1058e4a822713c41a380a7022549ee288902ea4f3451c26e5277836e363a0ccc0a903311e3e2dc878e87eb0fd411f5275865e1a5a939c64d08561232938c64d0ca6469a937d22f22f947462cc87c6975f135c5d750bd81de4742198c24106620c1a57ac34121791cce2eb8af48d330cd434c42b58016004c08f425f8e660c1c15a825ea47f48fc79e526d860249ae2d7823ca4d3004c00880c8a4a7194492952678d5a4602932c42f0c45498e331926284eb1a2413a868aa4c719bc311526188ba117c31a838ca4bf1a3c15683268e2f3ca43e98716a4ab0d6492a46d99e7a426c07186d8a4bb437c7ae91a08fbb0cec3ee525b85ce3d3c546525980ee08fa3ccc7990b951f763eb87dd160f03c45835257838602ac1375255867e3faa929c4b3205d49463e2870306663cf415b909aa49f0d6c926c33f06f1492e260817aa49309543a75247898205e2920c58f0a951b66312920c85131b0404140f186764902046c2890119039e07380f10db149161218f55006f09b401b92438ace0752920c7051e5a3cf415e909aa47f0afc84d523d8c6a1a2a86fc33301ea3cf23a3c33b0e0a3cb43a3471786ae1c5a3a3ca711eb61a5a383c03f21bd0b063838747058148ee02a80c8a47300340088078a46f18d42a551ad867646b453850f7806e43da91ac78f0a95483e26b8f30962b483c3aa45f18be22c52919c00902353eee7dd9216a4630b6c01d82d88da70a543698290a45f003c00480b2a45b141c1ab81a296070d5c5814f75870e045c7ba522b86be48aa26ec4ef08021374231522ba32a030c02b81aaa2e718e48b9522989aa06ca913c24901463c5a912c5dd01760a4a894c345163a0454894521785ae485c0e94fe580aa3f92911c1e9052548868478063051d487e277920c96931a3c5a4521d806a00dc16e508f852a423c1474a7789de29da90dcc25182e07fc60a521986c633ca127c00901910236046824e9da713cc1a28ed28e270cac1b6415f8e261c040af52138c7213c49095129a42e44a416b521785ae15c416d52158afe)))) (q (q (ReplayFast.packedGroup 6 0x12f41c54a39a126107c05a85ff0c02016451c8499075e0eec51e8cd29473016465a83a51472335451ec033071a43342b782270d1528ee12c8cc6947328e40198cb29473016403d84bf071632ca517c03300f612fc1c547a7883e02d42ff87490f4d25ae05a8cb88f4f107c05a85ff196a16548488397001e00242848faf12d628fc51e8a2d19c60ef43d38cd6945b149488a496b877e0f1c4b5852509620e2c5178a2d222925ae2848cd5147628e43d3c38b071a115c3d1c56f1e5d1d261d98cb88e571acc8d146f98d8e0bd485b46dba436085c1058d8c8c2b0d3c27e8fb48a771a3483745378eae1d64243c7051e5a1d4c091c1232135120616790f688cb015c0178464886f0bb43a48437019a14da21bc74b0e921ebc066853a800716bc0014403890e1a820eecfbd208901467e2807280071634001800903e6198433393090006014401e80330902196c334803f05ba00e400b80090806185430285ff04de077421b86db1936325c62582bb04b2251236dc6db076201247888e8b154a351a36dce811cb2291c7784615890218547d1817b1135185630a86db1dca0eb477c46db87620f0c76e4615991232041d48c7289031204644815b180512060ae81571a8d10de61a8e3d076238da201ce51040e07ec61a4051800600242c686670cc201441cd896b1dba3ad41da8ee480a3000c98486690cb6199c330860500a200bc016803108c20b7413784031ed61be4240820d086d100e0018051005a1814018826f0cb619a401782dd0cce118400493090cc2077437c8403090210de21b82b90576352a21bc953128a096421b44819d163a041d18e7883bb16341cd40518b1a000c00486670cc2014436d839b0f45000e2d5858d0cc2199c00181dd090217fc32d93090c2a19a436d87a3220a1cac7b58fa305261e9c7678e79186e09fc4a747a7877a007c7308e8b1526361a3d1ceb5077a3b92395cd19077a342a36dc5ff2612198463991051932312c5fa827f2066310414980f6890312046328c89076a3202240c48107860ef476044819d8e0ee477c41dd8cc2199c2c6865b0b564c240018615071a1b6c6448ee522123e8c7308d8702a21cac240841502a2011c1038e8b0c1e44bc68c827b1526077400e872d1c7a1d3481f92428e570fe42fb8ce71d163c3c00c8a468db716ac1c686610cce163432d93090006185436d83c302ba12041f783f90bee3b747418ce11dfe442400c8a471cb912062d5838f071a13bc98486690cb6198439591110bfe0f942408e811dde337c778801904b6291c72c90990432207c3f2826f2496490a240c5ab0b1a1a843268481090e48d2395cedd1d463a0c3078fa3221208648978d811cba0bb468980450e9209ec85446db8cc231cc330910918823e8c609804f0b560e3c1c684ef2612312c10086db20a617dc2eb8beb193246dc0f8825718691b6e3308c412612312c1008fa31826013c64b86db225e17fc5fa930d04f60774395873f0546094412c8b6118691b6e6258c411932441413e829310411856028838f071a10cc1ea8a5707520ec464d8c8122222b742ff8beb192e312c64c825b0aae16cc2e587a30f4e1ec436d9135186a490c0e982b1068618bc13886151679295e0288c89075a012477c911115ba17fc6738f0d1d163c3c12d8219103e07c4206826f1cc2346402f910e80a3014464483a71d8d01461d183b118c9000e33386610006014470083a31bbd25ae4b58ec707423be24b5c39307524c1a37cce2f1c79100e0fd820d1ca6391a028c58d0cc241dc6f640038006100c2d5838f0cc2434c71290cd01023f0472c8d110082015c6bd93090cc2337c2d5865b00a20524779896b03aa1be4011913292d7052421982b1021e34ec06980c48807000c2d5838d071e199c33091110806295c37c924321a6020476e896b141e3d5a52bc003080616ac1c683f92612196c3308a5704a2434c0408ef31dde05242ab82bb1f2a06ea52bc003080616ac1c793090cb6199c33090d301023bcc5db82bb1045100e984866108051be683c8e368807434c7128e5900a3080474040038cc2000c02883a9222237da028c6670cc23802001c6610cce16342d59309071a000c67380511d161be489c8e6100a6100c2fb85d71e1e295c0f882571c79100e33086671df216ac1c6838f09de0ffc26b83cd141e100a37cc201041a39848748e3c880716ac2c6841b072a4c2c4b1405187b238942ff8e8b1e1a3984787820104b6014c0f840038752000c02b90cc80074c243308e691b02055423586610cb619a42d58ea31b023c04984800300a2365c2018e911cb901461068e8280070144176874b0e923e2c06686f9208a04b472e800321d2440c6cb4ea3856207547514e9184023a0a734c06b2612198471285ff219a3f047488e69081a3412748c8250402476c2068e90a61f015403d530d8b5616341ff86a1079a4c2e326854aa61319843348dcca60f3b041d18edc9b4b09640dd453b8c5e14ec8134d919b2236940fe8c1a977b2ef478d5305893627e2370c6e11e354a2694491a29ca739641d18e52a607038c23053018a1245fa78ac4e908b613542954437886e3c52967c4ef08b53a8e6cb8f0105763a8a919c011246510de78684371d990dde19e92cf06ed4bf627492fca5ff3da428d52fd88b64bee26a852e9c5f38dc1d18e2e9e5f) (q (ReplayFast.packedGroup 6 0x77e0ef87310f5d077e0ef89a306ea2e2c4d185730c522cd40488a5b16b2080c4c9437583be0f141e383750ac20874105859320662c9a2c9c5730c522c7a2b0c0910d22138c19284d909a2168452d85730e0e2d847c6911704a218a48e882b10aee16541ea84330b2615845e88be308a22f8430b862f0f5a03348148f89157515865b085770b46011c7c683d50122296c12887970f2a1e7c066905907262a1c2b08bcf20523e2455b45938b262cec2d987990f55168604885a11ed62c9a2d0c57f008e168c895879486eb077c0488311063216844f98b8712d619dc3378b6917320dd45a5836912a927ce0488707222e18e453d47af83be268c0488a0b13f61c1c88b87af0aa218e450947af83be27ec2b9862913de1364268869109c60c948e88a170122296c4d18a0b06460c443d78a030ac2327a3d7d11708662d842bb80910e0e0ac41e08a0708a2284c30b862f0f5e1e5c2d1820513e5077e54d83bf03be18a4398868f0d22152c2ca809103c728444f7832306320a444f9820503c51cc604892a48ae301340f841df95360eec1df85710ada14fc2a9902121e60104033805b13de281c5068a1313ba15fc2fa8a110b660a0439881df142d1cc630b853d0e62079254dcae31347159c3d941e384fa253a0efc68f0d1a16640ef409183c640cc0488ad68c531a4434792dc812302444f383b303c6089457141e3958e02440f189e68a9f280c1e08a0683c7078c0668795134607dc314854f0dff0f1c1e28bb48a9f153c1df83c7170d153e90a854f078e15845e7462983c603343ca89a30afe18a40fb86770dfe168c1e28a7a8dff18a433b81e3019a1e544d1857f12d61bfa543cb5314be12545df8b9d225e29aa53dc54f0aa22f7c2b08bc283c7268c0fb857f008e078a2fac69106460c643468595225e0a3c2fa49a38c5208bc571499396c216545ed8251008e07c45ac47b38d221a3c92046ff83ee168a32ec0d702ce050a324c79b209918a6048926a8b272cbc5938561166d077e23e865883af2f341d98a06812307dc111822d1882077c048914d03ad11665508b87076e2ed20ebc1d7063200c4191868f09b21a3426f8a6f091e32cc32c8573071a164c1488459169e2cac5d58ba104fa0f044c88b9d083e12844c94459875e0eac5988a3d180641121cecb71075e2db20ebc39d03ae2d8488b8cc508a611645b68b2b0c922aba22cc39d03ae114c66283ab19360c4418f82db0b2629bc18c866309820dd42d18795019a11645a38b2316ee304c24a4459a08a2c7c5518a87167e2d0c0a682bd06d222e20ebca6f03ae0e945558b2716d2420406687950cba25ac2d141d794de1bfa048c1df188208b4111823103ee0244537845903ae18a437fcb6d16562abc5bf8ca1210118a61d28ad283af136426f849700620c4418f8573222e0e34662843308a60b6c0eb8b670c522dec5a08abf153a1ef45f2462986220c7c16d8a6f0c522c8c5538b6d15122de423880d30dfe268c07588fc8c5329bc3148aa316562a1c59f8471057a268a314c629157a29ec5578551057a185c3d990448c53420439687790c5211c4324cbad0f7a2a3a314d025134619243148a9a88b329bc6598cb91742445c5b68b2b155e2ec42369025151e1164343409183be136426f809109223e4a550c3bb07822e0a51ccadf07822b6a048c1df188208b411181f701222b6c5678aef15422b1c1db857b21022b4c0668cc50f2a2bac2a885a28123016c0ef8c41044600c40fb832309c6136418c831f09be4244148905f01c2064c00a80cb012244b45778a3915a615ec650c0cd0aa6385a0efcca11f1232ac6508fa3188208b411182310d221a3c34385710a9615dc2ca81f703be331e1dd8ad283bf2cc45aa8bd1170e09f42a9879b03bd32ae1918ca116c216540188573071a3f2c1168fa304620c4466383d9212e09c46554cc7a18a32ae7cd81d6994331046558cc716c2136426f8ca10ca61232651cca315ad331e56983a515ad330e66183ab076e2dfa661cb9d074a2e0a65cc3af07562cc45ea8a3d00a6300c8244cab994232cc6558b60996732cc1d283af170d32ce5d083bb16fd32ae01883230622134426f853f19462e841dd83c116fe2e7428b911707b2425c22f82710c72075a651c3af15bd32860188fc2993f425c1384c9b8a9e15444b58bc319330f645ef4c4184622b8a61bc27d03bd30d62cc902098272db40298b22976f16542fa4b618d221a3c2b9854a94df15f42bf8b2a94af2e9c1ec8b9c947b2f3c1ec8bb494732b1c5658a5f14a528be5988b5514be29ba4b5c5530aa22e4a3d3c5ff0f4e107c4b547a78f4e107c05a8be9083e02d465885ff0bf618048498a39147a01545178a5716c2332c1d28cc896c32d845db8cb49807153c3cd4bb78afe08142a783a50f362eda5f5c25903792ede2bf820500aa0abc13b80c900163f0c8138caa96c32d841d283af19a92d8666983bb19b528be7c68033071a0e2c8668a2f00f615bc274823702da4bec22f4a5799ba0e941d78cd9145e339251eca392126107c05a8cb10bfe17ec52b8b6100660e3451e854d19ba333c2be8bb6947b424c5b08f8d0a9e28f466190ab176f081456e4b61996a0e946594a3d8a9e424c1088a3d199615fc56e4a3d8afa0e941d78cb3147a333456ec79b14bd295e65083a5075e327c6518a3d8066) (ReplayFast.packedGroup 6 0x2442c180b70bb6156c586825917ad176e04889eb04b228322adcaf3144a11642c180b7078a0ffe5a98bba816f024405b83ff1b2e280c1088555003a11547c587970b4615ec72843ff8b060ffc897860c87ff02dc0488cd5078a27ac108903313ba0244191831904720a3c4a589ee816f0ffc2c180910d221a345868bd71416156c107801d037a1c7c3d0873f054609dc05b83d520b22edc5ed40b780723354188838d071614fc2ed8a7300c2022450f80b68bb709dc13d8b3500ce07d21ffc58319aa138c26883ff1286176c5dc8bd7161e28fa2edc5db078a0f0468f49438122250c5108b109287096412b8a428bb70e4c0488d97140628dc1088b97114a1c6c13b80cd0bb63dc459745db808e2a1a2c1ccd501221a44347856b07ee176c2fc92b90472160c4a18d97146e2efc597827d1149250e1918319052230ec102894298770f144f749438122250c61d83c513d530ee12b83c513b1250e4a183c504fa28422c1c091161a282c51f8bdb166a30ec12b858299ab0244191831104d60fdc66a4459944a2b8c22c8af29ca319945e34e4f81222b0a724c67d13c5347e33e8a06997301ec9428ff688b319f422c4bdd8cfa2c22512c67b15e5288612d8a24939f253c4a3827d01222c4c12c8bdc92c715bc3144961805e015c0b1807a92bf0b9c65c48e7884e12c422d48cb867602648d848c786360c3416b48a58422095c51048a39a9a306c0a58d1e81db239c076449f9146127c4b084a312bd127e254849f12c5228e45088a50936228a1edc8c7119500961ed80249397003481548cb9396273c24f88ca9b47261425488ac982f368c60b8c25040636aa60bc21d040a305a723c4cb1e7139168278f271f7111be237840b218538de153874e9c5f0d4427d8cc89c4b1f4c8274e17a1721e025afc3291c2d1cae79487d31e322d7c3954e1785ce0daa6e4c5e51f4d36ce28586a2949f0cb45274d9189a213642984d8d86b23d7a6c3c3372405338e1ab89de96c343fc0fe82171ccd1eee5b08da0841b1eec671820d042207e47274ce399c607ec7244d818d8e3e826bdc35d0d49352e36e86969a8f1b1c57a4b538122365c12c8b5299ab0c8c66a4d3b87560f1462b4d13897a047a688c6c50a6130ee10781f9042230ea685c09104d5339e6dc83691b91338e72281ff1ce133861a086ad22bd337e363896a99bb1acc9654cd98a2a108266bcc6518e60e946484cd5812209b2669d1d523a5333e8ef8a74999b0cdc12d819499970244191831104d93326197837c99733c9479591fc99570cbc30a4ca186ba328262cc3b318b1328635e91ae993f1ad486c41af835e0daa64dc4190a3d319e265846298830d8c14b4c1383e60a4a601c51b1ed22a32144c2ff05112fae1a0906297cb13bc2314bdf867a1b041ae91b2979b04f42494ad58c72130456a4441a1be462c2204285848202f41424bb5867a0bd48a44bb186c647825cccdc118360ecc6e34b8b874e3092596c36316592e0e1ca8dec96ff13e420c91ca96f70d6c8d94b779ed214825b9c3551f4d2d8661681fd1b5d2d7e092863f09252d668b88d90952317245484b4b8f023cb48d04b4789f61caa474c8e91cf52d0e284848e967f0d6c8914b39860201ea59bc3691b652c9e6df83691b612c8e2868b1f89da14ba55fc55b17d52af61af91e09577132c1b74aaf867e418a555c25719c92a9e75583b1078e0ef47564aa387460ebc62e4aa1877631aa54ec51d1ece436254dc4bb203529ee1df91f094f30ed41d18c6694c33d7453a46f9867a1be252ec35f0325296619e8378949f0d441b543dd86761c1479683dd14e1254e049900b160123a674484711acd239e07780eb11d103b64a988e701da22624f9c05920cd268e0b49168932736646da820f184525ae1a0915e92cb1434297479f8f3e37e46f783ab1bc525764ae8d5108da37aa4aec46b08d2356a4adc4051a011ebe26084608f3f1e7c6f883af1bc11e7e1e083a91bc91e66274852c8e630cec7a88b008beb19f45d045b182e601fa2d0c27d0b61164e81985f48b17081456345678ace2c8c10d8b1e8acf08241028b4683bf25940ef4375801a00240a141df92ba1abc4ad40f78076442a048c3750b160244383911701ee077c2b3906515ae279c1d88ade8b1703dc0ef8ad713ce0e9c56945678622134418f84df0c723e4422f437595c6077c07b82f395ae0ecc4f341dd9fa2280c1d98b9c81ef077c048803106ea0774921870701ee2e94659808100b22cac0b982f316d903de04881dd0e0e00c4921837500aa01640408ad306320c8c14783a507462d645398b35179a09ec0b980f686f716942a541dd8122020418c837500aa01640ef832303ba299c595828f169e09ec42142f3841220920eec37502920ac402c82f3075e0e941bd82e303ba0c4418f8b31164e05bc2b341dd841207721bdc311063e0dec0b9816f16d2159e66282da86f7077c26884df19660e7488b837b16710bce1ba831900aa136402b805903be024419184df051e0bcc571858d0b16125c17d856716be103452e45678ace2aec2068a4e8acf164c52c8a610ace29e22c9c59316822cec238827f1321164e2068b7717c6159e100847112b103de59a80f716e50bce18c832306ea015402c828f01221a44347854b0ace07345ac82f3129115865d28b8b07422ee21bac0912545))) (q (q (ReplayFast.packedGroup 6 0x8ec8d046558cae19542a546ff8252359a37dc4a313f11a668b4800d1f85097e12f86988dbb0cbc8cd836c8db313ec35786dd23411b0e3598b5e8af71acc2bd46a385f605e2338c50b0d860d7435346498e0a3cb436c46298bca3ea22facf291e31168628786a28b2714343e48f330325162e3828f2d142a3d1434a4583a2423ee22bdc35113ad110627691ba84cf03d4220426584ca099c1934005857200122b3c25b013900d604480351e65137652d84dc8ac301841cc42a794be3f5c89840438086006403940d581aa0a9c37d812c818b28540628a708a9f1b1481d44598d1a0d8c7a443ff8a1241fa1ced157097a1efa179c4fd0e1e146a16cc39b0a8a0f4a0f1c39b07321514244848307d20e34954800b07a611220eecf87001242b20ebc50f0ca21a8a05bc4531f3100060eb8af30cc60b640008561016e159c0eb859f01220c4418f823705e62b1c0ee805520d21e320eec57f0ace02440ee912f03c60f146cb8bc70aaa19220f1c0910b3e08dc0f142f3816e2b1c5798001012202dc2b0859f046e159c18c809106460c4456586010c0e0a4413689ce85b300042b080b703ae2bcc33783ff0cc6159c5638a5315de15fc026879b209109f627d8d4a816f024400081d715e619bc13e82d90ac202dc81982f2816f2bcc2b081d70cde0ffc33186010c0e0e7405b81f70b461e5c7c5809115962b0c6d28ae685b340cc16c42f395ae0eac56d42d985e6158205bc1d715e619bc02c90cd0622134402c81d720d200042a78091063e0b6457985612066167c26f846308b2181c05b445986221344048832309c609b45e08459080225cc4b8838115a515a6019838a873b15ec2bc8be284fb19c4561423b9c4a1f120ebc23b0ac21cf457980010ac208ec1ce827d0c4a02442a885691612085437f9033174215f48678ba10756167c0eb8091161206ec2fa8b548ad30e7413e8625012215441e383af078240cc58285a113fe2e7410a83d9174e18045d585790f561e5c7c581bb04b22d3a1ced033073909f613e8b71073a2de41dd86290ade2da213ec58304fa162c1d783c10776164c41889430ad218a452b8cb28ad315bc2b48b8c92872f0c64c8b928b270eec1d789430c5225142b7859317c125162c98b9092871a443478cb3175a2eac2b78fd89063162c1d780910af240cc6598bad160a418410a8a8f0f563e3c7df458b97a6162c39ed0331965162e0488b09042a1554348868f0ade41842a58a950aee43422c1c3c707660efc5e98ba112c62e1a13eca0714260ebc1dd89ff12c627ea11dc5610b3e0004579809106460c4418f85670e7a08ec13e858b0b06250c4f58a0714260eec4fd856f20c2181c84b82d713c228344ec82731061250e048832309c60c4426c84d1063e137c1e383bf16122f4c5c3856f20c2181c84b82d7152a2f3c13989e310630ae412e89448b172dc41e389f68b07024418f83110c4a0b642cf823b0b0627ac15d858a8b07024418f83110c4a0b641e38b090dfe160a39ec56100021cf4579478d85ae2b0c5678a7f0572254239ec0910b3e08dc2b383230622328c51c8acb14da181c1358943128d168637f83af0b411bfe5b882bb17a519c656782bb15d516865d682bb16d9160e5b885831661162e04889eb13ee27bc2c1c1fb12a11586571855b8d221a3c2d5837a8a9f02442a78aff162e0af4541454f9f9e0aec15f8a8888b302444a18afb145609745ad42af8b2208ac89c4005829a22da000c001144a2b8a000c459159600042c58af30ce2199433e83ff078e15845ea8b310b2615ec5e8879b0b41000622c8acb000a2bcc00082ae88bf01ec017819e8003164c2c580910ce219941ff845f0ab600045248b4110622c62000c3ff0b1602442bd85a30f2e00047c5858315ed00062bd805b07fe164c3cb87951f16033481486071286153c37f8b97037a291400084948dff02445898b170b66185c3c6455b80b629b4180917c8a9f024455b8b1102d22e5c8be8a4288bf0ffc2c589ef142e2844509857f0c2e168c3cb878d0c0e16cc50642af959611640028af308be19c433e83ff0a9e32cc537858b012200cc1578b051656168c3cb87951f1603345cb8a5f1466299c1f88ff4855f32cc0198a6f0b16024427184d909a2137c1d78b091662168c3cb87951f1603345cb82af145e278c13b80550ab517d60488b0904b217d222fccd508bd17d651e8cb28b072e5c514445995e61164819854f15e640cc2b0454f8a9e27fa2b0c3c7076617d22a7c3af1a3d11661138459010205cc6638ade88bf19f46594459844e016486643ff812215542a88b1684fb1bfc2a74005800a2b2a05bccc30ac100165128af309a2137c22c80b700660ffc1fb919d0faa0f542fc8005044e01644f9807f02e619c422f400589c6136426884df000a28fc51b83c11c910016048894b000a365c58683c117b900162c1802304ae280c59a827d03e20a8c00289fd0e79280e5638b970e3603342bc8c36929702445ed8b13167608442aa8831972e176e2bf90ce8b0708440fc8b3487ff289422c80b71c9e335419183190b06016402d80550bb60a3c4a5827b10620ffc12c8405174d252e4a58a728b072bcc512867d0b05252e53583ab14cd176e59a8b2b07562cba2c1d0eb0f3d156e26c8319197102de51280b703ba2ee450583ad174902de22c8a2515e6) (ReplayFast.packedGroup 6 0x2142b34073808238246d682050afe15cc5768aef20ee016c2ca8e0f052601cc0ec85a30af2154470681e31c2507666e58dad008238246958d5b029a1ef44578e13198a05e2039c22d254901462b9803f008238246958aed15de01440a581591ab637fc1e28df507660fb46f5847b227d014e0f98deb0b2e011a028c21d054e36b481983b31bd5010669580411a0236ec0288deb20f230ac00d91091b5a00741018d9f007e3e1c88b80650866356c0a580d3152603946e586e7045e1bd4842924280a301046808051009237d2028c04112b501262ff8047881a383a020cd2b00920154030805f185637ac6d68dbb00820ec46ff90391c26291c00d82030762011c6ff40499a5601246cf910f1b5a3e1c6f5805100a637fc88b84511c2636ec0ec81f7046208bc6158dcb0036011e15e804700e61ba43a6867905de38520ecc0491b3e00fc0288dff1b76443c6d68f871bd6014c872825103c2383c0f88201040607620f0cdbb221e36b401f85fd1c3219fc70a807f1b96020c6158201008e0da444e41d9985606e62d88dca80a33e1c6f580491b3e01441d88c2a80a300fc1188fc0809334ac0168dad1b7601446fa9111220a32fc6f581b91bfe0124615822b00663f02024c257004e083c0ac8049154a01cc70986e71f162a1433a8dca8373095c013855f1856083c02490e10452372c023871c80a334ac0168dad1b76009c2b281d91bfe157c615820f21c208a46e58047057207842288389071e0f5401c8cbf04ae06e438f87230de21bac02841e19a56372c15c8c2b036a384c16e8aa50fd601240ba90551bd507660168dad078630ac11590cc809b16246e5404782ba055c6ff90651a5500b600e8dba805712d42b0401d803a30ac0f08deb20f238242bf855503f200ac56e8d008057007461581e11bd600ac6ee90790066016c0da81d91f822ce411b402b805a00ac6fa402d83c237ac00e8c2b00b60edc026402b805a3404015801d185607846f581f9220a424c704804708aa1c6c0668a3d1ab60eec87c8dfe808f094412c82571c1a32fc1f986f2805b07846f5801d1856016c0da81d9008e32fc0168f871c120ff41dd8dfe809b3e1c7044047809a007461581e11bd607e489e871b019a12548498e0e803b08cc70480471bba00740f08deb0ae21c92119c047077e3772023c04703c237ac0fc82331c122b7c24a8a5f1c1e44bc6804adf803a1ca47c58b97157e32fc1fb8e0c846707846f582330e4b441468042338e4a37fc1e182331be91c960f08deb0b1e00743928d5b1526291e33f8dca8ae307e42b88abf1c1a0efc70486050def0ee46fa45898cfe37fa2b8c0470e36033424a8a5f1c1e38241dc85ff1be908ce0f08deb220a34040fc9111197e095c2b88ae683c32b7c0f08c2b003a0eb41d383b11bea37746ff90651a5619fc6158dcb02ae17fc5238e0e83c32b7c2c4805303f21bdc6ee802b074637fc1198dcb03c21ca4540cf8b220619cc70941e183c22a0481382771a02356c02a90891f851bde56f856500660e3c21981f915d637d41d48dff1f8608cc66290651ab6372c7098d2b004e034c0a686f695d72b7c02981f907b244447068cbf20061c6c066849515cf17fc7074adf9c1216240fc81b503b20ecc1d583a5075e30ac6fa8ddd1bfe2b7c01983fd172e015438d8d01019a2a0256fce09036a076465f83b3074a0ebc6158ddd1bfe00b41f883fd129648bc88d84f1068e114c1b74adb8b5648f256bc00907312b3e34280030d152b2e20f900487db0e341c783ed07ca11142734ac781a605340964ac5806243f2514ca2915191b8607186e10f9d2b0e196837c956f0cb43aa87571e521c1478c814f1e790996048826488b3144c22c495f8652257a551c33d16f52a560c38f3e94f70ec455147ab876e29ea2bcc5790f5514ae274852a87ff12c41ff48e789d2239a4f9c22713e52a3e2e88b0a9513029c7144a87866648fa0d3c183034d2a0e9548ac494f30c4c9634a738d623cea537c09123492536260894c94db144c77a411194c60442165c091059529ae14e928e81731ae405c46a78a1e19543534a6782122d9a52bc35d0d7a0a5a524ccf323991cce1218732948b425452d8ad4835f06bc28e4a4397461dfa51fc361064d259e581827f237906f61d990911bd9008e0118967037928f602784952052381251cc32d177928de1a886b325a928ce218914a945f17ec1494a2b987207fc6354a298e0a1e0437d4a258d722752510c4a113f1287e16f867705ad142e28591c6941f1b145074a178b7e49d24f5c9eb1976278e4f18caf04b232c2509cb03244a46f2295c509096214aa508c4a90a3909766968ca704ba34ba505c6af25d903260c9835f0191281e6ec8dcf081a33da36dc6db243636ac0fe8d9a940725746f18dff08e23552227c44f1abe38c24ffc33324b527f6287925293f70ae47df815b1f2927be0aa8c2293d7278c6ce82571b71278e12e825b1b1d27864f08c0b1ada055c68e49e193c22fec0a88d3093c305340a58c5093b30a545ca828e939f106440c4973954e316c53c89719546315a4b1cb9b0529252e00780090161251e57e81a2928b2b547c690949287088c89c483186be1f223dfcba30e051e3609484a323891cf606b836e8e1f144c59646dd869e195e35a85c90db9164e1af859288831aec26184408477)) (q (ReplayFast.packedGroup 6 0x154e3288a248a7310b409c80ff1c59131e2f581d6887f10fc7e68a64892b106428d40fd8212066c0cc91cd0616028c07e8619002a0c242609043035512261af8b9b035511ee3568af488cb1ad428e44558d660daa10dc6c5043511468de8407880e2c0a226c4ed238110de85a912f14d910362368a1c880b000427343fd872e0e6429f800907190fe61c688e687df1afc1cb86a107dd0fde1a3870b01420dbc053859287e70e2c1c4800921e50fbe2f58db287072b5c1c5405189d60142177cf67193d098e58e8115068a44a413182d6857b0af476583a71dd90af61df83b31d690aee79487d312cd069e1e481a6854f07047f9427fa3f218e48d388e4831f3d3c0c7427b895246843b787cf098e1d4c50842659b7e371c1d28dc084b30fbc9544257943212a45bb4233865628da118c46d08d235aa117c03b2485087e35e8d7a843b1aec6d9421b89862592100cd6b1ae211a46b741f5857e07d20fcc6171c6907d67ef81be83e308c459241e384ca074a027c04f209107862df8fdc83b30d5479a41d58a1a28c425f86090f3106ee70f81bb1cc607f464541bb842e07fc61e41b9a3a6334c77e83bf190103de5b090ff1c46082c72140cd8a1212dc507407f8d6a32aa039c76b2341014e23c84e680a3143420f8d10809b1ac46ef4049838a2aa2020cc170cf636f461682031b5d00b636291608047072c5be401f847a00c411b401d81a6012c366401b9b76007400f8e09003637741df8c2b074a37ac02d83bb005a37fa00ec01f1c12006c6ee83a51bd601042a9879b003e382400d8ddd077e30ac1d28deb003a367c6dd9093077637fc011847f1ab628f46d6859d1285008e00f8e09003637741df8c2b074a3e4c6f5401d8092372c00d8ddd003e38241d28deb00820eec6ff83bf185600740b5816f1ab634ac7df871b019a409c011401d8036377400f8e09074a37ac1df8c2b00b645f465f8dbb003e382400d8ddd077e30ac1d28deb2126383c2a9801c8093007c704801b1bba0efc61583a51bd6424c707805b077637fc2a9817322fa36ec65f87671b3e007687d801d04ae1c7c6d6873f0b3a1e948108d00808f2aec0c94041803e38242bf8022805b084403980311b3d00ae0b58698803f00ac00f8c2b003637740208dff074641e46f5402b803e30ac015802d1b59010600f8c2b0082367c01880471bd6016c2c792e900fd011e00f8c2b0082367c018801b1bba0e846fa85ff1f82011a00fc01b1bba0ef4026801b1bba007c0158dad074e0ef46f58dff20aa44146ad8dbb15263402020c0410057006c6ee802b03ee08ac11282291856367c6e5801f074e0ef46f58dff20aa44146ad8d0102a244c454086e6808f011c680402b803637748738c2b0dee00ac680804900a500ae8738c2b0036377488283a71bd5006e0288c2b0056382400d82af1b59006e6dd80f7003600ac70490651bfe014461581b908ca2574249801d1b3e44346e5820112b106e60158e0900a230ac016c231005903de0288c2b20f200ac70440518056382407b8d5b00a2441c6f540f7803600ac70490651bfe03dc1d88dea81ef006c0158e0920ca03dc6cf910d00d604940be8dff1b9605742b2803d1f0e44248569061071e00446d68e130866081c21b82b1149a3c7408c40f7805638240288deb22120102028c01b0056382483283b11bfd00fe01e90ac8057014400d90611c2600fc0158551007a114c7d99117233a36ec1ea8d9f1c1a096415d81bb0e3e3e2c3d087970a72172a016c02d1b3d014601f82e30b3e006c8308686807f006c6e580511b3e445c01f8453045a37fc1e38c2a80a3372c0288c2b00364184709803d01ee114c8ce8e0d0cfa1a4c70a40f7878e37fa028c01b13e601060168dac8057006c0fb802b1b9600fc6cf821703fe30ac4f98dac807f15cc07b402b83ee006c01e821f042a08246158d9f1b5a2b142b99117021e075200dc01b1b75008e8198dac803700ac6f580411c12006c1d78dfe8037006c68080510046367c01f80411c1234ac6628e131f8208b41118fc31b9636b43de8d5a80e707dc10d81b8805701440118d9f003634040208e091a562bb457790770b3a36b410280731bea00ac1e08dfe805715cc83b859d1b5a3f2c2bb8055007e00ac2b0807f08ce11fc1168d5b204a372a039c5731f963e3402a803f1f820f94116807b1f2600ac0bc8489084e112483d40518046367c00d8d01008238245768aef185601446f583c5078e445c7c68df51bfe11341f291150ac10146615804107663822011c01b1a0201046958027004630ac00e8dad1c120ecc1c18dea804700746d68e090422008c7c58797070601446f5402384222e5c22a8abf197e094470683f90de5006e00d8d9f003a36b40208e09042234ac01380231c1a2afc7c587970082382402980518aaa15f42d140238036367c00e8dad00823824695802700a209fc707859704ee08442aa856b07ee32fc042825700460f541c6800903e9014600e8dad114a32fc0288053a06637aa028c57d042215541fb8e0d219e2afa00dc0bb00823824695857300a2008400d8cbf1856014c6d6827b14be03343ca80731bd6101484b8df480a3014461581d900a7088c02c8f6b00a507660288c2b0ae602ec0208e091b5a09ec52f8729019a1bbc3ca80731bd610146fa83d91f1a425c70683d5197e) (ReplayFast.packedGroup 6 0x467c50245e18bae4b3c54790ef0a960fc42d2860c8b7314440c384b30c72109c83d84ef259e1df400084570b722e622d0c3511269063e8fc832d0686194435c82970b42131c18983150696179c2a581cd0c6e2f647f382df01260b8c071818e8af31894472425189f20f2420c840e813b02f494a408786a22e72001c45b0a2a000c4298805083613e428f87810e0a437c54688690fde12d438290df10d241b40718f2d06662a1c34a86490c4a13bc23084211f1a365a001c41b08b6000c27e851f0efe3ca478c87890dc61e043828087150a200a043c12510020cb478d91fd01c60274171814d02f21faa001c45b1006000c40184f90a3e1e043c487050dc62a340438814813b12cc25d85b4810f1c1486f885f0fda15e40788a4f10c9000e0c0881309f2147c3c087051d863c6c071809309f2147c3c08f2d21b249d431285570b7e000c0438427096641ec2308f8d04dd021e01084f904a2215c2da84350c4e12ec09a90c30c3a0f241e5808710b202743ee86ed0bc21b3a001c5110932129c25688570fd615e409a903110b2000c97c49fd8966109c287865113fa1ae42d08f4309192e76078845497330f3c8f48afd896649ec259865315f92e5e27d92888c7b18f434047dd89f60d4434f8fa7094e20243ee8856972b1e043c486e315092e465c88874972737846f883a5076637440198c20886f194421b4b919016497442c4b8b97222e4c1d28b8a972737941df8c1e9723373c6ea83b318391876328861c970f37e46f183b318452dee5cc803304c92bde57b80a5002916d62da88090fe603ac42b4b79a22e46741394b779f72211251fc68d048628fa5b8c82505ca21425b0c85b108620545adc0bd23b1116e22d86b91e3a2d5628a8421083637da01dc27104de00ec7f14b2b868e0dba355c4fd2525187624986ab225e187256bc08f07a51a9e0e08f208cab0d8c2e785d50caa1a9c2fc86aa940b3f8c13846d99c8a212222dc865140a3c7456b86d9022609ec25984f1084e2cac22d4b53895a44ea595c4ad0fd9116e197835109f628042bd81af0f0218fc1718f2d21b2189422d90ad0d0d1b665a7885f0db2214256bc4fb140a3c7428a885310ce0cd420e851f0f023cb45958695096618947b987ef095a10846f74a0590ca484c56b8a04969f129c42f4a059e3a484c502886910ce0e0420e85150842374256bcad716834b0c5964b3b893212ec596ca010f121b8c3c08f2d06a20cbc86c927506d618942df88e516592ce640d91a110252c264338b09108a10643144b35883221b2598c4190fe12cbe3fb84a910e92cb694687ec965721a48d0885284f709ec2dd4b19899a43d258bc5bd0a952c4e20c929484f7465c7b940ef8fee21d442c80ef0fee21d413d88588bb307345cf8bd88ba317642e8854a95ef2bdc00a4069810201a2361c3510d852a0e4178821104e179420d8cdc940b0d1c5028a82962302448b54b0f862a2f62586cc770f5631647544b0b86a22c261aa898c960b09ac18d92b3118d10ae215849095ff03bc13d42bd857a335a2dcc5b9151d2bf621391250afa2bee1c292ce95ef3f8c78b41c38486070a579c013085a452a0e1c347038504c609b8130946b028451a4aef8fa6287464f92750c2e155c83a4aed80f63f0c575c05503592b9e18a919f1fc504e6288835f1e62064c09c8b9a929b109c277894c95c31abc49d4adf8bde2e02098c13100292b7635788968e4b0d4c05e872495af46640838e4d2372028400a81370d4712ec3514ad58d6a2b16357886a957f018400a4abb891e453424845eb83d208e229ec0110012047a10fc7910bd6087a073c0e70a79037606e828e954b1e4497b4a35814e0052352c12d000f1bf4003461f8c3e420a325ca350bde0d842d786b915c21a9432591a69527079c03a926c950b0cbc07891fc8ea3155c3a84a8186be090c1a38105008e12245cd861923f63cc2023c12f01f2011a536c33303292996019817e820b0d1c08247518ea2416252fcf23234128f619f8a3c948f1b043544a3d85fe3f8251bc5ef06c2090c36990ee943716ac3054a118a3e3d9c7db49f38e0a286a3d8c5570c5e1ec43bb47a18c2e41c21fbc4ed07ed1d463d0875093a323940404967869a26424b2c33d22bd256e33580828f970d7c0c385d70686090c55690ef1692332c05585e91e96258a3ded11b1f661f023d2cb9b244d1e662ee89e88f2f16bc7cd46e585e21b923cac6c714b11dae35786b513a11da636391808ecf1d1c3c0474da0962a320f6c7cb03da018c852473f8fa642ca392c5e508321da2391c0bd19d51c7e27d84190e330f247dc80bd0bca1c6238dc4ed0435037606e871a8e3b0d44195904f053a3c7a0f0c27d03c23e9a38dc06302851bde2f482948deb1064378c5e519b91bbe12183610bde20b47af86d30c42166c8d38f548dd302f468146e79f6e3d9c64d46cd9ed2326a35fc29d17511af605e80cb1a051a662608f8d08c116c638187c5199a2c022d1c6cb12d5101e3e984068b2f1b1c9274593824a27f22c4c781193515ce26082fb15aa425431c85730d0a1a2c3c889450b5e179c5478a5a8afb194c9854579826a27f201ac35b0a2200d459f41b38a2247a40d940a9814602a400a457783360c248f04437886e12322b8c56f0711159e20d851e880f101c34f455f8d8e3dba01ac0350325))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea26dc033005e1172246c05700b645fa0e2c1c50471121e2308490806f00dc1384461a20e123222dc15117ed10de363800286f7090c19f91891ec505160a28bf71836056c61143178e223ca4177c7051e5a1dfc091427f929645f20e6c6af1245063e7458c890406398203cc2710ada09aa001c0030d5a0bbc1a191f915aa0b7c346850f0ca20a5c13f85d71e3a0c4c18a831713fa16ac0e6863716de2c3c0c7807885df000c35682ef15aa143c3548c4113fa3c7435a8853108a205c43488050f7e437a177c00305bf1ab456a850f0d52310432886b510ce211440b8419007502c635789c680f315d416f82fb02360faa01dc3c9017a1ee2001c45b00f202c4402833b000613bc27c841b0a3e19243c0400380f2000c22d88050686219c01d881709fa326c3bf87811e521d1c5bb403b80f2219c001845b100a0cec1a1803b09f2326c435877f0f021f4c3828f2d209e29c434b8f5b108900ee288803b0006116c354861c816300ec00191f905de00ec03c845b100a211443484f904ae413c058886a84af0cec12b427f898e1f742a540b198821af440b403b8076000c55680b1084e47e431c84b30bd2178435c8003016200ec03c834308b609fc75b880510ce0d963a3858884ff12cc121851106be3cc409c83651ac502c601d800300f221a422d880506861ae443584fb0e8e1e04253851c80cb25344a2403b80ca01e400186b9097602c4422886b1c8a00ec40b42578fae121c3ed40b18d7201e412b4065800602c403c86b900ca095e584886a80cb175c21386b90c7212cc2dc907b0efa239431d80cb0002040c57b882701020192058c45b00f2000c40288450fde21a495d84f901621474433877f1e521f4c5bb904f102e09fc43540b18832095a03cc0b100f2000c8fc82ef955a17a417785d7151e0dec30542efa3f22ab42f48cd9058f184430785a5234d063e1a18f46816301e40018aad0d72116c8fc85e90162175c3e58a8f21de4b942a580930b4a431420a851f0f021c1476188028163000c35c845b086e1ae40c792e5000602c417d82c724e2180c3438625193e1f3c3a986ed0a3d0b1e00182fb00f22ab48fc85e90486116c1a190ef0d4e09b46b1894b052607cc88786530c1a1a1c20a862505de147a058c18f00f2000c35c824308b602c49388603058e3e6c31c84270686289c94c8461217609ac0818b19129604f21b2c3430396288c87142c796820d92058caad23f217a4121834321de1a9c1368d631296072c14980b103e63dac00986531799063e22d800300f22ab48fc85e904860d0c288835f02723cc47af81cb22ca358c1358603234e00e42ce8b8a80f301e424c8b6109b6175c22d8003031e01e425d82c70932144432a8b2d01022a0c3fb8071185910de25d84b3086d195683e86a7062a33ca163c4db0bae01e4001845b0966063c337867d0cf20b1c4728a83202648242bed11720662e2a26dc07908b6000c25984bb031e10de59d83658fee202c43a92bf04ad0b1e25d866f13a109fe28785d706862cca03cc079000609fc4a682c7169e380216ac6370b561a2a163c00300f20b5413f803b05f639348fc87eb01962bdc09b86a302fa000403a805b00b20d9454191f50ca6198454c820d039a0b1c5a2403b8bae0bec7268343026a478c351927d02160054052803a84ff0b5403c80030bae10dc065827f084e18e483d863b0efa2394081800101022a0c57b80651a0630b4038913a80cb0d9488c857d16b20b1c0328661241101968fc806509b63e6c2d28b448afb19ec60b427f886e000c22d807905aa175c5b08b2f04fe15f41a88625095210ec47287e10fd21f9414f8a38886f000c03c82d50b7210dc2eb92c315f60be40e08f830b5e495c3af823e8afb2cbc36c92b485ab000c22d818f8aa61ae40c780cb0ffe1ba43fc427f89f24ad41a790d90f8a1f4479486e31e32069495781552275091e1a6884280f32d5435c800300f20bec28a8421048e19841539087150648248a6879e848f000c03c82fb0a2a108435c91f9048e2a0c88c827f23ea3f5409b82d50b5616942fe8b3d0ca90b569048fc7039601f213fc27f220e3e1c02d817c84ff4a9c90442479f0616bc7b8879e80f3000c03c82d515d627f41b287970ca609fc843863913fa38045788081160a15f454282470f760b2c5674b05985a16ac1e38e0a8f2f18e44fe86850f2e446404092990f762a12575c2d5086f4b0c70042d580060b5432986510cc2199421b827f210e2a14040920885ab000c21b87970d72109c8fc8081150a446458b85ab0b4a19ec2fe854b16b2091c16a84cf0ca91e5e17c8796886f14549618421083637ba03cc003086e01e432986511c024b0c13f91190c7202045428acf25321eea03cc4370ca2000c3308665054e4464582851100f204ec5754b05a4122a16414882f0dea208203cc34300f246348a7802f160910de2888003086e3804961842700ca18e42468f870d0110de2888a85084e40bc24684371ee23e0c0408a83220e2c5e7cd92990db52a169618553150a2bee0409119184636a454182070416371433d8df8950b0be47c185af18a63dc4502cdf91003374c1d28de28fd70d0c0e580ab02162c123eec247213d1bb620e885c8cab180c2d28b168c7718ec57d4065884e1234032902e8c3b14441a190b506c61954934824f1fd2) (q (ReplayFast.packedGroup 6 0x13f412188c482b7056c1b8496f8d5e1ad44bf45ed8bda488a4b4c6af257d253e357885886e3253c4b489cf06e125a64a780830f02258e7968ea4929f13f464d8083128f1e047968fb7106924fe3e98f29245a284c0929040927b1fe404c880e8abf2dfc48943e187020f820adc55f02b5248635a8ae082b71ad40ad8002923b1abc480415b8d5a473c5624155865a056c55b91fd0e0605542fa415b9e360cb455b815b23f91b368e589148abf000c1ac855f0d99242e20c82f291631e0476888b0918b1c5c3bf8c9a86cb0cfc1b246cd80061b343578a5711fe1abc52b88c512162a4448d490b8d5e242c462c4fd0df2295c48e8419118924763c0870512232a344d246cd8006295c36687691222238c46b84fb0dcd244627e88e599361e0479687dd9f6e23b2366c6f914ae29843ee88e51236244427d86cd1519239653086f909fa326c458c7810e0a2a344b647dd867e1d1c3c088928c53143c52341d9817a0762001c00314ae18a445889948c5318a445887dd000518a60018a57116218a435688e5123a2b749278af5115a2a44442491d91ca000c45886290d5a458c48e490d86822bd47f78929121a3fb414d9276923b295c20ec935134a2bd420e84ad11fe13e4601490f943228548b9893e92171ab49278a57126923960018a571162230c27e84191f723ca43bf88c5895a146a45ac41925fd22ce20c8c0291631abc314435586aa3722450c4ad1f4d18a6314898f000618a436c87dd94ae26ea36cc3550bca106c7d446298832020c3ee800314ae020c31486d9107d22668e5883490f71dfc3b2860e81eb21ec45080f5113122be8fb87fe912713e464d488b9f56183a43fc14d1c2d15b63598b9688ab0d4422a41e38ada078a307c4190c1d0b461688b10908313b48d4421f8a8a087a2b9c6b90ae5098e18d82628b430d3c2d047db81062182263c6b9098d1eee02a918c8c930cec32447a18aae2ae2395c6b525f11c961a789468e3f13ec3954537867614da378c269151118ae10a89fa89530d7c4b1439d89d20e7213ec6af04f90b7e35a8e2e81db052407640038836000a0f0c32d035d068e19781e0813b0b9c19481ae800f10644d6400380061ad44c680030d6a001a01dc3d105f21a0a003c00305be001c57080b10e3e26d2003c2df0006001c356850f0ca224ac27e8fb900763ca43bf851b095227f44e1400791222314003871f1199001e28788910d5a194401d400385be119c3ed809d1162001c0d1800309fa0d3c28f87810f123cb43718b5f132a33745cb85810c561bc44c5462b972e33742c084fd0a3e1e04796846724261c944cd927521b216cc315861715721eda392cb9719ba160427e851f0f023cb423386f1a4ea436432bc5c10b8a1e82001c921124613ec5088003121d068e45a888b09f6337428f80978efe1e047968aee800f001c04b84fd069e147c3bf87810f123ca438286e30346224c47940979242248c46c835109f628444ff851f121e24743c087890dc6195a003c8b511160d3c27e88b310fe147c94a877f0f021e2479487050dc6068c78d8ec3149e034c0258ac70042025c003409d90821bc404e465786861eec527409d90821c943ed82df013a24f432b891b09f20d34197851f1f6a0a7c4464893865a3c6c0a691fc910f39144e347258fb60b7c392809d11261bd444b47258fb60b7c39247db9162221c27e834f1216147c3c087891e5a1b8c457832f24ea1a5495785bf0c4a0bac4c78a110fb625a4472894e9217221c04e88b0910f0b7c49682df123e22c416f834d110e0dc43c486e3060a223444ac77d1225223619787810f123cb437192750d2a2d7c2df8625124a23944854887869a0cbc32b88890d720a5c27c8c9b062627f47da8781112a0a7c79691a1110e1a5444682f91f49195e1a68656916321044c648a989fa147c4d6884f8f023cb4971484185be13e428f877f1e521fae7dc892a8fd3231450888a88f734b9c47b42df85be1ad416f87b90aa6263c27c80030a3e1dfc3c487d30dc6413c3be89828f730b7c00185530f721f7627c8a1112d1195e14e86568fb72d7c4c447d18b7e15e23ddc2e30d450c1614f83048f7313e437a8c9b0f121b8c4bd877d869a0a7438942df8aa60b7c3be899685bf000c27c82df142220da3bec9c7016218a61aa86288e4b231445888910e4a23323afc5e5108d1b6627c8a1087a347e431b854a849b0f441264665866a25ba30ec6650cfa124a21bc32f035d08de11b823d006201ea041c003010610dc8c046038136180c97a4083800645ec041418f909e02f440e4083810612cc0018a570f7210dc7f7875f0102063c30e86d90d5e20ba30ec6af0f3d063e04080cb0efa063c5a9861c8f7310dc92780028f3f12b43fb47978f021a8e79686a281df17944104083810610dc8b780028107000c8b18003086e49341ad80830f2e03bc15dc6af10c903be21b879725ca03bc3cf83550f7214747d3877f0f0217747968b3905763a2c33f85151f091ee672292b48dd31ba442745e18bc2305a3cfc7e910922bfc4204797955e000a3bec821105e3914406475f89664462374cfb910391b666da8da90406308a351d18513e519567c68a2704d918766838bf504063412307c4f922e914d6116853504d5180e2df8bc48bc3453c7e345b9899640d22c4ce3b047915d621384db091a) (ReplayFast.packedGroup 6 0xdc62ca903305250a9e3f080990fcd031606980c4843b194410e4261946a1c2a0e4c1c91fe506460c8885c83eb15740fa413fa59a48bc09f41a3832226ec3578191137609840c88097054e26e425186fb0af61e0432086431e5a15ec31f83511f4e0ac427d8191012e0cbc64f9275035e18942ab85b305c60bac4ab86cf0b5e1eb40d1862f082a10cc34242a783220a9c37d87890dc61b0c4d042a7812e06441a884fb13520cbc173865684c309840c889ba84c309840c8809713721edc4d68d471259098613086b504c2064404b88f9137226ec19786fb0f021c1454692051e5a128c1a8857b1f4e1904321827d0d2a16cc3d842a3940209f43c0870519990986151826103220a9c5da89ac854f0a9c37d87810e0a06442b6433d84920052153c2610322025c4e989c50d5e025c0c8890309f60a9c5468bb513510a9e3828781095a1472130c2610547064435789ba84c309840c886fb05461dfc3c08f290e0a2a34153892d0df61dfc7948ce30f42271c37c899c854f0f8c67189aa854724143db88de84c3025c4dc819185461ad40c887cd012e0a9c430851503220a8c3568261105a001c80f81cd0842354a130c097054e098443042a783220a9c04b88610546338440a86cd0832128c179835310850a9e5ef8aaf016a025c43084a305461ab415381411aaa32a41b8833d10290dc64ad882c867b032c39188ae854f128c27b812911b622cc4924261894613dc20c87eb0a350736094892a832306440e6826108f60a8a0e6c2a703220734130cac5054507368b180970546098435786ad19be3dbc1a5833d0d5a0734486891a84c31abc4e04191854e0a8c04b819106e24794130437183420a8c3568aa30d5a1abc20e4191854e0a8c04b8191128209864b7891d0ed629d425188b483230a8c35680970d5e250413083710df20bd452c831306960cf448d88e31246172404c8241235a18940c8433d894604a44854261930e2a444844191866e0cf41bb82db036a038c0c887090e6a09821b6c62d21790a9e1ee82a3054e0db44da43dd8d5e0a8a1b6c6ad249d0a9e04b82a30d5e0db443089b5068e0a8c356915f0546025c4a089690946146c3bf8f29054e24d21b6c6af12822704357836d136a1be41b8c4a308321cec28d436d89461abc1b68921133204a41a9890a86db128c24a833f0efe1e047948705054e238c36a879505ea0c4c48742a7a56e277a151c0970546183c153837107ba27a42ee89f506da1bec3bf876511150db64b3832f06da25e414e899087bb0f7425186fb0efe3ca4792855e87bb13e41ee42a7812e0a8c307884f13ea02e435c85ab13aa218427b84a30a3a1e243718843065e0d341828b5f06d6209442882e3054d213e30782a3012e0dc4325884f10f613dc251851d0efe3ca4792891e909f0d34182884f09ee128c3d0888d0a39213e325887a86e313e41b847f789ee128c28e87810e0a213a325c6b90c9640523e6c6b913ea2ca2377c6ef147d183e30787f7012e26c427b87cc8f33202453a883a8d9b04a440a460f90fe1fdc15180970f3222c436688a909ee128c28e877f0eca42d405d860e91531ddc4be46cd91ca1fdc3cc88b109ee128c20c88a90d9923963fb87991162025c49c897d118b13f437348b197d60a8a44cc66b1c011e663fb80970f31083e1078e3c8f331e6427b84a30a3a22c44724799912622c447e460f8f32183a43fcbdf054521ee4c887e912611fde3fb885a8fd71dfc79487eb131908861109186909f236c54689248fef2abc15147e989fa290c64d47dd817a4a42151c2a310c91dde27c86e68e771e04382891111fd1bd61a182431a162a5236ac8e3151a24a22e2c31b061a0b6a2e0c6d50eed0f76373897886e31d643a98c9a85470f741b884a314021e04796857b0c8619041a884fb065e0b7c13e8fb7035e17042e282eb05451a1628a84c50e56182434242a38d9e1cec37a82a28f9b128c427851c87bb216c43283dd012e21843db8d4710290f763e687e9094613ec28e87811e5a1fdc1ee87dc8fef1fa427d84a311321f3619f87cd06b63cda3f4c09710c11f3604b8861102a1ede1ab878c8f430d4c3c645b18eaa16c438947638c4a327a04bc09710b91ace30b87a10f6d195e1b587590ea612b42324629895a28020aac32d09fa0d3c0aa851d035e21fc8e240038836000c04b86570c5226ea32bc6af00060d643638f6f0006025c45e862910e21be427d851f0f021c142b6c9a1151a23e21f1c8df151a249a1b2c48b08fe1a020adc6af0fd1025e001815b0d5a473c56a809702b6000c1f183650d5a473c57a8a9110150f8e0ad86ad0006020c8e7897b06cb1abc0adc15b0006025c5c085dd216a02ec27c887b1935056e20c808310ca13ec4a3851e812f000c0ad809706ca22441f186b315be225a1f1c00315be056c04b8365112e2244233837188320cbc27d856d19ba147c2c087811e5a1a5432b869686cb025c0ad836514ae2b721b2c00302b6025c3b488890b923edc3e687630d8e25ac43c809907c5025e0018adf012e056c1b283710fd31ad4466437180061ab41ac8f6f110a499c456809914ea1c243b188ad0b920f8a1b2c6af012f056c1b287f70106119c598835709fa147c7d480970fd10d960ad800306b21b1c7b784fd06e22214530836511590dc600184fd06e21b9c453437186b2))) (q (q (ReplayFast.packedGroup 6 0x6ac2889221061a183a107c20f1d151d2e1a280c101862f2c3d8456386360c342b1473b86360c3491845638ac62e22393c8a30e4e116e0a6845a8e4f355c6a883b3180905863c18701104a01c40b0465d838e449a2f8c0dd0cba0b6a164c2c916c5083e1078c88854f02d43f882a7196d0cf619e908e85570c6c15585f10521183e1ba8fbb01bb0c6c06e43cf8a2a3d5a0d9c3cf0365179e06180c106be061c11f823d050e071c94b40bf817e07922e1c4271ee914e61af85391da62e6c91381b28af3150c55a4355a5560b72182c4d5022e0e1c23142f3a2c60c1435a884300760c1417984a116b50bce1798035111d0c1645d82f38076210c01a83050d6a24ac251812906a6106c17943058f420d541a684a3032213dc2f38a630df61e043c48f2d0dc60c142e185d703c243642bc88d48bcf0d541a684a3032213dc37d87810f121c1437185c31e3a179c0f088e08bcf481446d45c3912a0d563d084a306aa162623386b9098f05040e68d5c86fb06444674317896633ea01dd16300750a7e2d7868a816316942e9403b90c200ec4218035053e1ad414f80b10b86020c9508f9712c61d5a14fc0970976183c56a80b10fd2205a058c0b10d6a02c440c8083053d02c604b84bb0c1e24dc0588886853f4a2c5d441ed867613f439391c50a3a3da406241e183c20b8c0f6403b80762182091c33b062d00ee14f884302461ad43568ac50fb600ea177c5890c2100ee8fc8651098e075c2ee85e70a9616ac01d897514d60a12091c74b05de0a7c42187eb06fa25343ed84990c1e0cbc27e8e451f722ea43888f29053a1c14796877f11e2048c4c2437d8fd61264307874b05de210c14f83530fb61e5c39d80e306fa28e414e8e4525b50df6197837c8fd70bbc14f8b5b10851d2e3ed8ed309e6484c1a282ef053e210c3a58b5b09321e5c72682fb020e067c05180a9026205ec03a894917511e5e5ad8e4517520a746d1474ba3f20d4c27e86b90ca2131c30781d70932179c2a585ab16de0b8c21b42ef90860a7c427879709762534307874b0fb613f47228fb912fe24043888f2906720bba3cbc7970fd612b43ee484f90861e5c909874b094e1f723f5ce4511991e5e30784990fb91d2e72289cc853f00d414f86b512550a7e14f88608d67129c48b429f806a210c49580831c4e0a7c7cb84990eaa183c3e9904f1039183e8fc86b90ca2131c0eb85e707a2152c2d58680853f0d340418e27053d0d561aa893a81ab03543a745c3817a2c4a176c1370c1d0a7e27c8cc883db0d0c3cb846482570d3c19784fd0306126c982900f086e47143bf8781054204ac79682ed193e49d43a5862704a638da074c34f065e13f4232827d0af63e9c3c085c71e5a41d43138c9e818b012c0628f3c80430cdc97580951e7a008407441978b861aca082c40b09fd028620d851f0c921e0201ac03501422ed44c440a1806a02844c64035806a1fac0f640d9830e04141a3804724322b9c0cb8327053e03623f5c0a122f6214a0f6c7cd03d91f4611e801f1f851cd6127930e83db028401a88530b2e028401a88530fd60bf40f6887b129e0bf436388230fa2213c39a80f690f7422c91c90a5167e268a427d145010238aa3f5c03501423ff442947d1853620ca3d8cb7d242d1e5620c83c9084a126c86085188ed7106c25085188ea34b8c4d6403581422ed442d4003800613cc853803503391cfe27d851d0f023cb47d3833b04fa1d4434a40df8552040c06f907a8e1f29d445546a3895a10da314c41b18e909161228f1686fb0df4478887d0bca22821bec34d053a1c7444284f9095a0df22eccac306fa0cac3fe436ba07a04bc85a8bb10a261a340c384f301fa1c3c04784e708620a7e2a180b88143028442141c98efe0e5494d40a190a20dac0e483670bb22b541b582fb01420d0c3ed829f260a1e043518802853f0dac1a682fb014218a414f83430fb61cfc40486a30f02288239fd09503822092314c32f0fb613dc250837c8bb3144c17d80b90c6e48642ec40a1820e46e455880a70142132c30c81ad247605d20e4c34d065e072441986b5053a13e420d8fb483931ad41b582fb069a0d9c31480b90aa61ae44ea85ab10c20b5427b8499199207244a4473b8c72487a1b5c7cd0fda4bbc428836b05d6210c19786b50e7613dc37d84a30f020df4796829d24ea327c41287d110691cee35a87db0c53219441a877d0eaa1f4c39d436b8d6a4bbc197836b0eb21d4c31488648e771ad482747318b621cc492490ec8e6b451486a91431d1e392c8f7425f866a3cb412f41ff83fe30cc720820b1c410c2e18580e08e470034004814683ff1c8c0ff8217187d1c8e73281fd19191c666fd8c2702b234a2384cd251a36054c5fb46d5807a0e32368cc851e06082c72f46cf81ae3f6a139d2a904e51a9658a8a4e8a0f141c38c40e981d21a92357c31b05562762342c0fb02e9195e09a84bb02f9190e39f893e8c831b448f9460f81f6042c00a45d586760ce443e459589da00b20ecc241053a141c0ec44ff89fe47220ecc5e503b1162e2d291a7006d15b62f7882d0c9e13922afc50d22b10b9644d82e5116d146e2d585d50c25099e3168266892b0cec2c5447b861a09245ab441da5064c3a1f1cb8307230f8c1cb437b9fe21b4c941837a84e70e4413943e38ac20dc21eed2c5154e25c21bbc49d23b9) (ReplayFast.packedGroup 6 0x3ca41ab8fa713ae2c0c237922c8207010415882f30df2007c56f87e3118613f428e87811e5a040c23388bb24ea058464f41e38baa222444b889110f206f615182de83672334442834f03d906a635a83da80830ac417980410d5a065c35a82b105e61be45628040832f0d842f7882d170a193c2e98ae914362a92020c4ad008104e64da8adf1361010615882f3027213f4020834f08ca10dc3c6878105d63cb493a8c9f0b7e058443285ef17021ae481b895882c3155c2bd8fa70b02185c83940418082007c15882f302c226d42f78b810b1226c20b0c13909fa14743c08f2d0efe3ca40c1804106ae1edc7d389d7245a1604093816114c625d44d783391416065c13e416185623cb4382897511ee045453882551601050e35c85388273007c40a411789f614743c08f2d0e0a007c1a882df0af649d464f8fa70b0216cc30b88db199a1cfa08ac5811e5a426c30b8f2d06762c0484d874f0aae16cc2e04113917a3edc4534103869e22ea06ec09706fa1c3c441401f803e01043e68ad480830ac437c82f2803f0ac4179801f0082045404b81870686090c31c835f01ba03040618103059609ac08b811325e1045e7f4811706ea00e40c984d518cd040e06180c10206044c95841038686090c90e8b1b0205037606e82f90519037604b863901b9045615882f30f960102081c34304860d7c0c380dd0182030c5cd92970552024486e40dd84860d7c0d5879701ba2a2a020c10305f201041434103803e01040c886390a2a040c95e8b31163a1084153410385620bcc1af81ab05620bcc4fa86f9003e010408185af012e064431c835f01ba050c5d981bd052a1a2c5988601054d040e04b886109ee06445988236808304e400f84ef05620bcc31c835f030e010408a8b9b055210a408180df0352118c33e867f00020e141f683e90c2504562778387022e3db42318375231d010615882f306be06ac15882f3003e18e409c82f902c20d7c86b811501be0cf403180411049045615882f3003e18e409c82f902c206cc86b839106be4884124818704ee19f433f81e3022a4a7c52d82bc83c702bc6de8e0b03c633044528da082c313bc1c381171eda05820a1c639061a0b6c28b826282730ac4179801f0c7204e417081b30b5e13bc0c382cd0182030c5cd92b1055210a408180df03521e14231802b0fa200041f682c902860bba166c2b105e60d7c0d582b105e6007c31c813905c206cc2d7835f1e6213540de80df20f645a4131c787047906f615882f306be007c31c80dd1e6213542d7802b0fa22b441698063052a17a49318c2d037a382a09cc2b105e6007c277863906be04e408a8ed304c61d2c16e922114b6127a09cc4ef0c720d7c09c82cd0552064c1828488859b13bc1af8375218e0d54057831b061a2e7c90b921114b63ccc9078400827312cc2e1813885874b141ee8aa714f62a820f1c2c3059a078c26e449fa452118a1aac797173610a40818354836718e41af81870a2212cc06f8001173606cc53b42a783220a9a00fc01f07a306443f642d3861a0c6c16d873b04920c8c1af823d0bce079c9408014859307a42d4823c851b090c3cb428783220ac41798b31012e1be443084f713ea08de3f3823711760a8411988c2846f0644508889e82c30d7c1ba81aa803f0ac4179816105f21454164801f10c213141c882370cba01ec0088057091108de17c85af13ea18dc31985e916ca08dc03d81e906ea00cc32c895d1409007e17c85af06be14448fc81391e62007c32e828d050e07a41e885d322010b260b082f90b5e08fc2be823c843318cc16982c882871f2c331866f02862e6c14692650ba618320a1c35f03563cc486385f1028602bc186926513b23fea0b0c08102c2145410c8511093e218210cc2b105e60584616821906be3cc40c985e10f623e7402045e1990638047c4867f1bda14861d98e0a893f13143ae8e00843314840b08dcd1b7a432428a8219093e14e62628e008a43058415882f30f9614e40408dcd1b7a30b410c8c83079e14843c087050bc1158e6438c0d08e231a20b0c563068a0ac417987cb02c216ac2d2867b0bfa19b453c8b8882c30ac417985630a72218430782e30cfa02040b0875d05620bcc29c83910c51058615882f30a7221843ae82b105e614e41c8841509e60d1429092c507e2067c3f680e302c1183e15882f30ac614e443086cf0c1e2092367c3452455183e28a84c50eba27222f0c81f10561fec6c387e48ac70ac417987cb06be17842d2867b0bfa19b42b184e48bc30ac417987cb0bc20204430882505620bcc1af8c170d9e183c33e911d0a7e074c4c9875d8936128c45f460f982e183c80990f116b91b3e60b8f6b06be061c004837503e606ac2cd828712ba1fc433e82cb1325178615882f30a221d741af91f90fd61b3c2f08f6b01020ac4179835f0a221d742f08f31050e1f2c0c387f10cfa0b2c96189928fe3404c52d8b8a8fd716ac2d285fd217e1392367c2b105e60d7c288819302721f2c367867d01020f3c6418def0c0e37ec3f8881f14b600e44f146cf81020ac417985110eba0d7c0c981390f960f3c64187eb0fe2296c36788c705ba13943378f7b170d1fc65c5847f184637e41df8dd28fd718048f68b928f63030c6de835f030e382c2f08211050e0b2c6d047a18ce60b723cbc35f244206aa307c35f1e62)) (q (ReplayFast.packedGroup 6 0x16c42fa8f29018a069200ec079003a2914260863905f6043c0618065152605e44a280df028d0076061801d1029012e35c86a8803b01e400e80fb00ea01e400e82fb00962184083834501aa3b4c90b83130636041427e851d0efe1c5c43240fb8d72391c3544075803a01e48bd82fb009621840838345152616bc07d885b01aa13cc0cf80a325621894082807481ab0354082c49b10bd035627e851d128e217203ac4fd1539012e03c801d009620d403a80d5104a217415086dc81ab12ec17d8e4d020e0d1406a407580f2041c25d91f909fa16bc3c285e900ea1c447948f2d0efe147c20a8a170c1901d603c82fb069e13f408383451e3201d40d2404b80f200748bd804b094e21a203ac0bb024a01d40bd40fb838e4962025c07922f6012c27e851d0efe12ec32184670271012e27e851d0f023cb403c84bb23f245ec17d8107068a1e1402580fb017617b403a90bf02f64ab437b40f3a2f625d206aced309e6485c0cf83130636028c0548131240205ea03ac7850bda42fc2f486f705260c4c4a182d68097393408383451da613cc0cf80a3015204c403a817a80430d3c27e81830a3a47647d391c50efe1e040258705020a008200ec0c300f2035400e891711ae46d448a80f3123613ec1a882570d3e468c2c086b309f6235c12b869f0676147413e87810b661c147968f3d032a042c21a862723ce0f5c39f40f38186245c35c8adf105a246431f86b3260a10940e4401d81aa23b406a8977056201e40a480d501e6129c00e40f380f246d44ba401d869e0cec27e81830a3a47648e287810e0a3cb479e8195018a1a5434b80f3010a155c21a801d0e861e741e583c90b95035606180d50ff20cdc0c080d5022e030c37c8817022a06f440e41158186206c2f784f90a3a1ae456f877f105a384443087730c7e109427f840908e5035608b84fd0a3a1e04796811506721a5c976877f1e52060c15880790292202437c862701aa201208ac11709fa14743c08f2d0e0a1dfc7948183056201e419b92eb25a2038c97686970c4a16fc6668255201e46d417d85c5026626d41ab89d71f4e48b4069811482670d842f786b9206e15b206ac34f201e476478c812b04a6012c06a4117822e030c40a4117822e129c47d41178266126408b8143069e16c479487d31e3226fc50e8a1308da26f4819871e82871be44d74123a066284a08bc499093613f429b81230df20ac403c82fb0306052442d834f0b623c6438981a5024a012c08b86e102f104ce03c83610932298425382fb0d722e1441682d50c9e1e4485f909f136d045e19b909b1602189c12980d48217426c97688d681f747643a840c393ea0d7c03c82fb0266030c07d8179025e042c03b8619173609243c2828f0dee088c31982dc821701e409980fb01860d7c8f0886105f629140a18637022e44dc6e68e011b42126c415821503f6382c1578dae81f703ec0858166822f01e41af91e110c2030c099866d022e056c07d816782c612220adc07906be478443082fb0266030c3368637226e045c31985e902f2231c09784a8822f00cc7c984a11409030e099807906be47840b7816b1f2606ac0c980c1018613540ad8077022e12220adc07902de0bec03e8b25104a0b74337867316ea2dea099c07906be0bec0c3813302b605fc0be810b0c32092416891aa82b704cc03c82fb032e0bdc0d48f8902b630b46f685af0a41056e0b3878502b506a6342848882b70bdc17d835f025e059c5cd85c502b63cc20cbc07902660bec31b8633035219cc0cb8ab30592174a099c07906be0bec0d9817f02fa03ec085813317360cf20d9c825036619e46e68c2d040e084c2d285ab1b5e368488f81f28367404c9048a5b1ed62e2a0d4c6390c6e0d7c0c3866d059208fc0488218832f18e428a866f0ce6108462981b882b71bdc26a92d682870b7401881d321ca15e4343411796fa0382089c79910d9040e3dc886680f3007c3f640419aa611c46f0401f8082064400f80830282040c28a801f00821f6c03c82b105e6090c32585d712421a9c040812903be01c4602410380f21ab402082b123020bca03cc04103223c7400f8041010605043ed84a305620bcc37c81030d1a0d847a581910686090c03c8093015623bc2f9811302522a7c6ae8d55169214ec337867d0ba223aa089c6fb0f021c140898ec311b501e61b0834304864bd47a6827100f209ac51f8b490ba229bc35782ab03960b447bd920b03d6443c39341138e8e2372081c19100820d0c15882f3003e1be439987db0946044c08185a10f19044e02082b105e606443ed84a30e661be41ea801f1256045c49a410389fa14743b388f6808301040c8810305620bcc37c86b51175040e02081910226128402081910205044e04b84f9119e1b9c455410389f214743c08f2d0225010615882f30a2a010437c81030932050c356815b06c22b7c5c286a9105a135432785d315d21e4431d81a882870ac417981430082040c3fa8041003e065c53184ef0366225c44284fd014106ce27d85670f021924440419782060104960410385620bcc37c804102061ab40cb815a82070ac4179810302871ae40cb410385620bcc00f86f9020613e4020814314c610cc0f181ed0365050e28a810302860ac4179801f0df2040c27c80410fc607b446888cd11a604ac45641ed918205860c1851d0efe) (ReplayFast.packedGroup 6 0x1cdc3888705017a0d4c0c188351006090414d8a7120da0cc4142825f0506025415285e30bbe171c0ed80e6809704540658a5710c202941ae86ad068232847f5814122a201a440a88431f7202f4388876d104a0ac43f6883506da01fc09482e9036e217c677804b19d901a60a080cb102a210c4308fb90e221fb43b6807f06da217c0448b671ef20e5c03441158d6a216a089c2c120d9043e24d842504cd043618684e4821718b42644105870218b421f4103879213fc3b083e0815302a48e640fd85ce0d3421b40fb86661e04583878881f3021432040e9869a078206ac34f09fa060c19492950c2a147c13c87810f120c1c79686e321b20acc8fe40c5a23609ca05cc5050b05000e1a08002814b14fc10f401f8292007a044c0a50489021e0a481a280ff05240c8406583122bca013c02703e9012e52681d10e72404493c4035806a334412d8a3a806b38e45558e86804345ec01089750eee0352010c035009620e444980350112019443080210f023cb403f87631ee501fe8d0897680cb008401a806501120cbc1a784fd00fe042426084a1010d01fe06f897680cb019401ac7770172012c01080f9009602e401a892d00fe26dc27e91a1094e03a43e7407f803a269c062807f1355031623380c481f304242dd905b007209ea074c75308c902e605c88c501ab012c42e40b990c213dc373804b006a2062043d1c5035e0494865407583061e52025c85b106a01d402580fd00ff2b7c05c404b81fa01d44308149010e217c03f829d1086012c125909e80ff106c03f408781be04aa03ac0fd0656008403a8861097621940438f730c4a29cc34a829d0f8a3ca43e9871f0246210a043c4bb010e0a84062882b0b5e106c39540c5894e03a2043c34f06561c4c30a80870ea901d607e886509fa03e2032c0351225011e3eb87110f02035428e40218042011c00384f90a3e1e043828102808f0084023803500ea13f403280c511262172062c77f0f021e2479487050dc63c6478d90df1f920494071811305c6491a03ac4f9139e477c8584047808e13f43fe86e7100d01ce04c883480cb00744198855083201d2010c85b0042200c07e80c50292007441986bf108601cc42b814900c901ce56f812b10c100860108805006a205c27c801d10d6214c03990df10d213bc260841b06ae03ea039c7030e0a021c97040219006008427c883f003a20cc20d80728043200c07e802102920194062c4fd172a159a032c43309fa0cb420d851f1ed20192010c01d00420d3c27e801d018a2e42010c14910ae2164253802081fb00d440a40fb8a3e1aac7d487810816125421191e681f312840b0404b8bde130402586b909aa132c55285ab23d6182a079c0bd1a310356206922c818b16c45ca8f29080e147a05cc6bf1085028e1a6891e811b1e0479691a111f5021e79487d308a1011e46d8035808e00d404384c105fe028a043c04706c6144c01a80871492011c00e8349010e02e4934808d144902e685a8046811b0d8c3468187011a27a2051c0b90d722b6a043c9f5008f011c06280a3006a011c4308577003a19942888135206218fc04380d5000e0d445a387d70fa6106441c8855100e060407892510e6103560518035008e21842888135206218fc25a8427091e0e4c04384fb23c602ec8f08abd06961a743ec86df082617941288846818b292c4304087808e00d441f88610aee202c05192bf09f2021a051c035008e218409a818709de109c2888afd0b9a0f343c74089803a25b2023c0a3008e00d4233851509824734917819b0612042421083990152135479880890de63fd408680390f5e19d44b940a989820424278901908ba18d496c40a3806a03f40234073866601cc41b4087999e21c203ac85510a602648ef8ec2808f011c3fe883f083603cc00e8833066613dc039c51f0f021e243718086808f45ec00e88650cca106c42d84f70a3e1e0479687050466200c6668696806b01cc01a8bb1137a1284023807316fe25da023c075006a011c4db807380ea00d45d88861207a011c09290b5017613dc06a885c808f011c1b5403590be219405180a900e6218403a91e323c20c245a884cd14962c2c01a84fb153618fc52f869c8153028c4328abd10c201ce376849b00e600744198b7f10a9028e03a84f3008e028c8f191e124d20c240ce80a900aa018409a8a4b0cae47d4180861d0cd225247478c4b07663a02051c07510ca2184212849b008e00d403980a301c61dba051c415008e0664279801d21460dbc05183090c322ebc0d58ff907f6017c02a904302ea19f433f830101ee0f3a039c4fb00e5011e0cc8047025e1e9430c404786be12240c980f9008e1354185407580ea03ec06280750aa6041407d8861107613dc424834d053a12842ec40fb81f6154c03a40fb80ea218498287810e0a03ec86f810793ea00d2082c9f500eb217c03a925d003a214203ac107020a202c40287ff0bca292c03a8b72820f041440587fd0e3a1ffa082cabd01f713e403a851d0f023cb400e91a111e9037e5a5930481ab126c20c83c90a321dfc3b287730822415c23a40c5851221a203ac49b10c100ee85f85bc803b0ac400e803500ea030c062803b09ee210c3b587890dc61df449540c58562007403a8035101d01d6158801d0076128403a40c3a2f601e203ac01d0fba210a032c34f09fa)))) (q (q (ReplayFast.packedGroup 6 0x1c1bb88188047007c0018932803f007c26080210d8a210429984d5083e02a2010c00310c5007e28081830026007c01084c3000e008c424842523421f143a286c5079214cc20f8846800f130c35686b10a6621d420f80cb031e21c43de800680470084261801f0026008c43a803510da1b142998415034d00d678e81d91075008e26186c50196127407940218006007c0098873109a21dc358823a803f000c22088628027004c8bc80130d8a130c42085330196135420f80a90f7a205c422886710d212741c080bd1a110076212810a802745ec00189b2800f0e0424e8d088007012c0518003000e00741a182430026061c1af8b49155a1f2c2f48f5f052a017c6b180c10b7e00844a9824306861bd4011826a802720540258007003a01e40518003010602ec1a180470e8e200a003c8510082012c009801f000e00d492e84fb00d22184256804b0fe613bc050406988ce4b22020c013003e000c25687e0806b007c1e840078026007c003879e803f004c25080ba8027012c00f8069010613ec009851d0f021c1454687ec8027020c27d801f00d2000c025833504fa14742df87810e0a3cb434a862500ea1f6c4308041084e13bc259920d259e293401e8119002602bc01a88ec80eb007c041804b014601d423386c707c501d627d80690006012c19a851d0f121b8c47b8003010e1152034c021009602ec4fc87810e0a41b479680f1150e426c31282b7098237146cc830100d100860018802803f028c025801f09f614743c087890e0a1b8c03a8333151a29b486f8093117e008413e80f10b7e293c7b189ae80eb000c025801f09f6023428e401f811201d400f80ba80eb01d427c807e8113000c003804b120e2bfc06f80bb1109021e173888080ff02ec001804b0a3a1e0438285b520d901d6003804b1452043c468404180fe000c05d87db01b9007e001800711fe043c4df40038006010400f88508007001c02080870146012c00182e7011201d404b808309f60d4436187550eae1d643e98f2d0ea6468c31f843721b21bec24c862510c249ec213813b1ef241ea03ac003008201d436187590ea613ec025856680eb001c03a881c81130104001808909f60d441b3814925860272044c0070096022204bc0c1244d022657f887480eb012c020800305ce0d3c27e86a28007001c020808709e6007c051885b06b20d043998075012e030c43080030d8e3fac259808902920204025880d095a083a061c09700ea010442d80a3000e021c02584a30df61e0c3808815068213cc8538d810ef6040407182e3240e122204bc0750082012c57f885b1a8e24ba03ac04b0146010442d80750f6e218457f834106b213ec42f8feb0966190c3bf856680eb028c66f809680831fb4051804b00422a0440a804b0146008451e80c300ea01044a2885080eb02ec025802109ee3c7442e807510bd030e051804b00422a0440a804b0146008405d885b0652020c0618041068e042412180471e5a1a5c34a85bf0c4a1a6413640c3809602ec06f885e8147028c42140bb80961f6c010409d8292012c04e81128147020c02586d88007292c0014097800e21aa04ac7bf1519011e27e804b008d020e00388648083012c5338020800f025c083804b0146007404a87db09ee020c1a1868d01860d842f78f4b146e2ab41218f5f0bae173c8c88b4d0c0640245b5814701761bbc2cd860712ba006c28e877f1e5201044e78af9000d030e05180d50096007403c8f1d0186210c3ed84f701b21fe42b980e90936206a06cc04b10861ae435e40d58096028c00e80790fb6145406a8819139e1ae42b988930792206c3bf84ff08422f2206ac8430096028c00e80790fb615cc3ee849b0fd221b2061c0950096030a051c851012f1ae402580d501ce0b9c04b8adf105a21846e684a31131025e06a81490f9a039c06a804b012e055405189fe812f012c06a8aff012e039c06c809710c227f440440e78d72012c06a8149012a039c56f89f5098e2182073c6b9009603540a480950f9a039a06cc04b09ee257c25180fd11b1035606a87cd01aa025c4fa810d1006012c01087db048e03ec51040d581aa1fb435c804b00421f6c06c80df103613042508e0081b3025c02586b90042192c0658d030fb603645ca8a2081b302f447940d5812a1ae402580e70c9600843f7409781b220540258115012e043427e80d5009600843f64115902a3c74025864b10ba1fa442140d586520b9c4af87250b26218204bc2b10096035428786510106025c01084f30d72075c14b83090ef60dbc29e9001023e036c848849681ab2184086804b01aa008406f881b0096257c3f940d5821a218478e864b0096037c59a881b0096035442440d981b21f32089c04b0fde2bfc43440d986c6144c158868d0096008454080d8821b025442d40c381961ae406140e78196030e6818845017a24aa04bc04b012e020c01040a584860dea04acbeb014a02543e640a5812a295c06186c10096218405280cb0282340c6ae913b02521fda061c04b155e007204ac04b155e0082025c11501860254025894e814b3fbc052835d0bde04348af409580962f7c4284089a022451c0cf404b8576012c08a917b0f9901a619982b1036a1c1c9818112809704541ae86ad0096418c1868fef0ad9012e08a835d0d5a012c926881510863fbc4128fb90e2a) (q (ReplayFast.packedGroup 6 0x3a5a11bc3b91ba908ce6be83b91ae908c61d383b91dad08861108c84844719fc3d04221875a3b8210fc2c30faa083a10ec21d07420eb4632421d98e60ee475a41bd837a3b6463e83a71d79086e77d83b9191508661db83bf18f1084e7eb8042841f083c10983af07663212109cc6d078e3b82050c0a10d020e742bc86d4841f322c78183b11dcd082e6168ddf074e37b2104cc971dde0e9c7664207840e321462f83bb1915081e1038ec5078e3b22103c3bf077a3c0a102c20518da32141d18c5e840b081476283b11d5d08161de83a71dc108061dc83c31d8906f60de8eb1075a31820dec3b9037907f62a0838507a5071e0e38c2083eb308c1d78c1e83a330940e88c2283d707ac0fa8dd5074237920fac3b70756373a090c4cb099a04820f6ce791d020e9c62541eb9bc237441d28df083c732041d38edc80070d64121833f1fe23634369800325063d5413582cb0441078662483a71ce905c61d883a3188904ce0b88133074a0eec73d41df9ffe0202011d1a70045076e0ed81df08da11c468641df909633c20edcd0f1a2e11ac67a41d99b82370c1d68c1a83af2554806899e83a732441dd8c6483a30eec60e41cf872a21820e5cc1f07463072003c00710c100de926833f062a00da0e4cc63074231c207ccebf1db60e9c63f408b811603e20e3cdf1077e37420decc6f074231f20dcccf9076633f20dbcddb1bd20e94703408f89d2109c8bf808f09cd06d60cb803d14c906ce6028471183d06be3a48cb483570e5463440f987ce0f4a069c0d3008a03e20d4c50914ed069e29f9076834b12ec1c141a3a0ba013a0cfc009071d037610080dd1d3611c475340dd88d603720cdcc1b1b8a054c6a6417389da001c8bb886082db0ed464241698a5e1804296408d804205a40b9816d159602320cccb1922ed065e0cb8de51bf20e8c6ea408d8d8a06547c988611406197c334839d011a15a40cbc801075e0eec6e74195a2ee06462668b19229a2d0a0c7ccfb19f20e8c67b4183904e1a9441741818a12123c30e84cd0a5d05e6149894882eb13a4930410f899e043a0b8ce771cfa0e8c74241339cea0ebc739408d811a355a06cc0d90265042e2bf810a82df090c23d416b890a187a0b3c5651f95058617582e712a1037e17280df1139056e27687c1005e1e2a0aac021043a12dc35d865122c203c47a18b18829f40bc2138460828b1934215414391d211ac2348d6881b303646c184711e0904e66b288e908da39fa099cd791dbe11b477540f18a1203c2097c17f028a1fb2057c177015d04ae0488f8d222e0f9453b41258ad63f2a076c0ed23ae31341d68e92824702741c7408f811e2afa090c4870d11045e25b863c82270e5c2a385450225045649e881882270e640078011146502be05787ec804b228c22d8024821f135c29740b9879202e2086c38d0f460e2a085d08104121e6a084c5af0b15041e25c817680bb40f402e90b4820b146c2f482c682070dc483b40fb81f61fb2080cd510296348a07ec11d088e455207dc11d028903d61fc88e7007a3cba079c099107503c6846852e81db3a5474c83a718a103a62d7808081cf039c72b81fd1c65039e10b820b1c35037e172900d117103761188e9e81b311a42358d8a81ab0c2483540a381462c343d58d3a818735640618c2680c329a403040c3829634a2060cd570296349a05dc15d1aa902be38480af029605646aa40af9846053c60240ab8c5a07fa054cf87220e0044004817d02ee0bec09040a3961a028c1dc83a118d5028e62e83ad1d59028635d91668107109c216811e80bf0be43444025914630140ab8d1a80070d640c581890642026c0b8801500be0a4401292f5014216fc30086cb09a6000c2e4808281430c3c8af4025804a05c40c481850316005492a92de80c329f44f2814b153d0096187835906e6026c2df80a306420c3c054860325ea09b43dd8481004a017c03086f925ea02ac04d85bf06420c3c1368189030a13849228707023202845f280af01da03d2057c299152d02a604d85bf014606240c282f51ec2002402f805525be073c08c87a90ff6207c3f2882301d6290412e40a385fe028a050c7a90142002401240a3861e3f82050c7a92486295450489ed040a27c204ec5650ad6184a04bc22721f902366fc846b1bc9000e001886e8113000c257408780061ada041c003107901fe4a58bc080f34a3442d40758612436a034d0791b81012e04580b2808f0fc488d4041946a09aa01ac00710c212ec0108509089900b6016802080472b642a5401d81de20ba003c003000e470c4314007800e00848df802109862b2c01084c3003a13b401a804104361b14420853309aa105405488551066204c01188568083008422084c3003a001c2338f7d0d8a0e4442c88570d620e5424e8ee4806b214c00ec021000e46fc01084410986001c36288410a66135420f80a9003a00d442f84670722109424e8041107e04144384041872a1ac47724035803a0084362884109aa130c299841f01521054276821b10ce20dc40b8869004717240c18102803b0084362884109aa130c299841f015213d4276821b068e0dbc071885d10be007440a401f870212746e9401d8792060c24e801c80270c0414f40078042470c42880070e360082003c013003e008c26186c50a66107c42084d501521ef422084c31036) (ReplayFast.packedGroup 6 0x2b8a02ac2f90de21a9a024c021097a0084268836f0a5205cc29e84b707320084268819d008e0c641b7852902e614f482f837917161a4418f84df0cfe16b406f80828083008400086ad1b2100d601084ed068e0dbc02480350ed20c0c01a80490ed2037c0248347006a018c8ca80550082090c03380ad201207cc2c88b8a81072db44fb83a716d1019e01083f700aa00d403190070092218402090091f020372031c0350fda008401a81a10a7a1da402480410606016403184bd01dd0156010834709da0dbc0108041006a0154004806700c614f404184b116850156010826100920104008842d01ae07cc01085090b36167424b4049868e015404b80210d8a16bc938864d00922aca04bc02100aa01040f381c3006a0d1c1fb84ed012e0dbc01085091efe031204bc021096e0156010870b0042010402a83f7006a050439987ed03d2079c0e18347048628d4053809701de08a432a8170812f008428581e9012e08ac0d740a783ce090c084842f055a029c82f80e0821307a48d38aa9044a012401085e9156614a430640a7885e0ab4311925f0cde0a2c81b85af0cee0fd202ac0210e66142c0f481e7038600d41a3824309da061432c85790d8a16bc2a4868f0c424024193828b206e153c2df807b043e148c0ce808b0f8d0106010859500420fdc01a814110c2029c02080550fda042401080350fda0fdc0a0876910c2010402a8129039a2494173819a821302ec2528c0c814f00d43b483030082015405340c581061242053c34704863c7432a80210b2a16bc1c882c28083008402a8769006a0d1c1fb84ed008214a40ce836f014e12f4800811f018a0c0c33586770cfe071411c926504d22aca062c021096e21843f680c524d6037a062c6cd1a9901060108243034202b425e80350a7a12dc02a83470722028c33386730b5e04241179265008102b601084bd068e031401e80ad16f1015601a80810042070c02a8035068e13b403d836f004200440e180351a25037e0b080de80ab00841a3824307ee13b40ce8fe5051e0d8401083f7068e13b40ce8fe50526072c0c68aa9045a01520c6c021145e17e429940558042072c1a384ed033a029c01a818d00f601542d785ed035d072e01a8080835f00843628274831b00840c680350a1206840178083157506860108347232506360108035068e0fdc276873d2305031601084bd018903be05d80ee83071b140104171873e0b0a0a1c1e1028605c4739415f8396308c6f183a71ba5050e0f08171077a311a082c3951aed03be60289ef033502ee035819b02a202ea075d2370735038e1e383bd1d9502f60e98c88817320340c187fa814b08740f1409da2c6027401091790fda063442e85b510be214425583810c5a110c3b8870d1519027601091630abe45e43f6885d013a18c43e1862500421b2432f8851102a19c407584170006232c0778105106902760109163097a157c8bc87ed0d922174052808110a2205441280eb082e000c0388f1517f6027436a40a585fa0a7a04cd23320bd025641483811055024e25c819480e702f44214037894a12ac430850922a62c7c4044003806e008420f8073016a000c8bd87ed0d9609ac20a87c301260bc44b28081017201c45f44093800600dc01080730f4e107c05a8cbd0d961f0c8bd87ed04d6068420a809506f20c34049915d05224a0c7e9841d206604645f48cb5194a06bc1d3814b215a3e746a74095800600dc01080730f4e107c05a8cbd04d610541ac809381de050a039c0370042107c8bd87ed0d9613b41a0915b22c62d5c3e1837901c60ad4171834b22a6057c43040378042107c8bd87ed0d9609ac20a81df1ffe01cc2d19163017200dc10881ef182d01ce01086cb2302008420f826b22f61fb420a91630129000e8bd80210126000c04081f701320cfc36585350f85000e0498073000600847b2841f04d6105405280b904e241f430286e480070cfc01086cb034242dc7aa85fb000509c6010841f22f61fb41358415012b0254077c27110c9025604a8806817320a4417882101de02e2052c0211eca45ec3f6826b034207dc8b180a504e62164405874d0dd109ce0fb9163014a008420f885d082a09c62838842814b0cfc0d08359014a17ec7aa40a181424bf2039c02101263d941388073100509c6010841f10b90266010841f0f86026417e882881331f0c0498f6505fa207c04c87fa806f181401b426b84d609b6285802084d7210c010841f10ba105428280bd07923ee438a86df081e0e540aa8860812b215404a884682bf12940af421180e2305461282111831099e6a882639aae0e946a74251a2fa117a0f6c1ed06d2082a0f6c1ed03ae2c9c1d38c1883af39b459b8e8082871d7c4384139828604e20b0c16103ad092e125825084bf39b462183b31ce109761d883af074630646db90af1b6108c61188c7a83c7078c76041cb83960ef41d88dce84b7371460d83bd1b7d095e7358e6d074639ba0d1c587034509461288eb8846308c475d41e183c239ea12ad0510d41094e35685270809094676a83a718f1092e12583a1075a317a125ceaf077231b2124c5af03d5091e36a845703fb14fc0fe800f073507766fd8c27078e0ef41d88e031bae07746f34245983a0edc612424197fe0eac5fc423b848208ec1dc83b718a9090674a8c51077e3a8211dcc4d078a))) (q (q (ReplayFast.packedGroup 6 0x67c22980e51a9101be8198e63015a2b9478183c31df60f940378e0d017e44fc430846d1b1102fe2c38ae508ce066c27384831b12013c39686fd0ef215640fc8d4920c23c4a05bc09f012e010c0368ae523fe3e1c00488c903520f940d0409f812e010c76480cd23fd025e021806d15ca375c042c3fd03360214086800b00120e6c16c853f0712112407a406d97ae2e342b287b280c7010c62f8c8b0aca163c031809f0719018e2b28a0d15ca47fc7c38009071e05cc0d483e5012d010e572859f0086317c5068045190a0f0463c8063192a418460080b7015a0f9403790331c1a30f40368467033604ac27381bb0906408c60840b78ade15c41c6800b00120ff416c817480c7011464283c118f2283457280631c1a100c03785990d4202141cd8009021901be05683e504a9018e0228c85078231e4506859f15ca185c03180ad07ca40cc61e806d08ce066c09584e70376120c0938c1080db218489f846d1821018e506859f15ca3e3461883f3086640cc0dd802718020ff40cd8084808b053c0f04043878a375c021804500c60ff45728225033e114c69f814b1f1235fa031c043078a2b9423f8063044a37ca031d113018501166eb83c7008601b403783c51dee01140cd8bcf15ca40cc72f80630e3202161238fb280c7066c23383c7078a3bdc5e7807115ca02b41f284e720a2120c7068d850346052c30b8d4320c23c2a022d0091cbe15fc89f83fd0ac242746c283f11a2a3c246728281010a02fa021c3c5078e167c0228ef70086402436890091cbe44fc35083fd0ac2361470683f11a2a013c1098ce480870f1c1e280451dee2f3c572819b025638e410b8043023e109c27383e503fa0e34005800905b1010e1f990331cbe011c672819b08ce2f3c57280ad07ca139c82884831c1a3614027872d0e5e1bf437585590086350c68a803d00c64082022c3c515ca0694112817103c2119c0b9847d08fe445c7068d7f1b2e4bcc81980450aaa085c72d804f0e521cb47c586fd037e156409682b11a7e034405b41e18106067e1cc819f072d05c60b0817103c20e640cfc53f033d06963f681710349089606b818d07ca08340fd847707320e5c008929c842b09045fd41c9839231c41d78c8e83930ec41e38eea81f303e40e483b9075a3aca0f2c3b307562fea082c4a50209049e30b81a2817f079409380be83cb1b5c39781e4841b047c0c6844503f5074681990770471059623c81fa82bb0744693415999f20e9467e415382ba0ec40ac8153078e3a7469c81651af1074669183a51a41069e0cd811f084e07ea071c1d1034e0efc1e38dd2817b02f40718f07077e3b1a044c395011107ee12984e701c20126188804880c301843f641f59816301c1db8c0e834f069c0e841b5939602ba0d3cdf9077a37520cac1f5078e0ecc6f141639c0a37f41e38c288127105c42e40778336047c2ba4069a0c205fa014c19b02c20894034802900ee05841c6838b034e024a034c02900d20c040b08183032a1a242458196821733dc67d83bb19f902266f38ded00fb1a4c6f440698b5e00a201dc54b0bd200ea014c029021605840cd805700b609a426680e104fa065a014c10b011a058401480691b7e0eec6e2406980d2371a014c161011a01f401780310216119c0a481631ed641e40da81fb0506085410680290e421dd46fc84390111085615c82151f2a3efa141c1fb1baa18ac6e941fb9a4e34941dd8d20836b364c6cd83bb1b31058e0188d95005e348c0b0810b02c606d41578dcf1b4e378c0fd8439105506d604681610369058e0cd8161023e109c24684db00f9042e0cd816102161234866410ba22e0a0c6ca810b050602346e0410b82ce0a0c6f28161006602347bb85550506058c86680591aa2042c6d342838066434a13ec661092509ee005800f00f909e61d283a31e0d09d61d78eca84e70584138c18301fd05d60cd8448812709c4213816302e900860498020806f00dc010425384a60082050c0a10041041e083802082d305a40104191832200820cac195004106060c0802084e34c04010419983320082134cb43004105d60ba8020835306a4010408f811e00820adc15b0041045e08b8020819b0334010410f821e0082078c0f100410436086802081eb03d401040fd81fa0082130c595004108be3de802084572104010422987de0082028c051004107560ea8020844b283c010421f87fe008210ec831004107be591802083d31e9c01041e7945a00820f1ca3100410786590802083a7450401041cd8f9200820e5d161004107168a980208387455c01041b1a14200820d7c7c10041068680e8020833b06c4010419b8a1200820c6c523004105ce258802082e312fc0104161897200820a7c4b70041047e2748020823b14340104109883e008207fc533004103be298802081c314bc01040dd8a52008206bc525004103162768020815b13ac01040a78986008204bc0210a1214ac330814e8123163c81990210525020e25e802080cf1b2401040638a7e0e3a02ac02109b21344024852f09c60c9426f82528093008402a8049098612f408e85b514fd01560248091063e287c01084c3097a48cc010905f096e107c2ad911300cd0126010832309a206741b780492386298c07f84b7008e107c2ad806300aa48bc937806787322e2a031c0212386020456989e7077e) (ReplayFast.packedGroup 6 0x281c65a83df1bcd006e084811503d1005600280fe801f09c4002c14f004a003c002867f0cfa005400d805b009d0056002867f002a009600780050cfa19fc0418027004a011404e83ad078a3792015ca2b185d009605380250fd9009e0928612804b003c002867d0cfe184c00780050cfe02fc04192a9001e053c6a9805100a5006e0e3809f048900560f5800f829e029c041818d01ae01240078f9302120e640048113031606140c4806124660052007c0050cfe029c007801b17161d04021401b800a029c041808105f20092007c0050cd6006c33b867f029e029c041800f005602040fb822d10c204242b481b702ba185c013847104c5009e6ca80271b9d00ae00780050cd6006c33f814f014e21840d987ed02020ecc060400f800a19fc0a780a70106003c5c580d7031a0dd40a0838f0716061c2a183e502c9003e0a7802a800b003c0848004804b14f482f4005801e009433c814f23fe199c33980ad000a3ff405380ef09aa16e42d780b1171e037c0318dc2804b001401280a31f1202dc02c814f000a00940519009047a029c00280250476053c051900922da1f92012c005029e3e4c0f5400f800a053c05387ed001e011c017804101ae00947c98059847605441228c208083003c0a78f9300b206340208047005e003c05387ed029e020c0898acd02a2279202cc18300de011c017814f014e1fb4029c6cd10c101060248040808f3e240074025829e003c3c98f59014e1fb47fe8083018a48cc01288a2805f053c01791ff001d00be0078005029e020c01780b7031a035c0248a9f022500be007814f1f25003e007804680231ac440e400f80a6029c3f6800500f22e2c132800f02ba0534133400f814e0204041905f013200bc007801100b214f402e815a80f3053c43080dd014e001433986050b5e020400c820b072a01f2029c005029e011c06e886100a62e2c3398605011101767c180b280a703740a780a71f86020400589cb030e014c02e8faf0b6e40da02ec04901ae063406e814f0106036c0fd4053814e03a2023c0a7000a011c1248080808f011c00280a30cce03e433981bd0c2e19e407685f703da024c0434047800a028c33c80a50ce606f43498018804b16bc03c4005800a053c0538083012e010c023805302121fb42b4802480a7012406b818d13960e3c1c5854307ca014a023c097031a053c0538083008e048c4644047814e025c0c68127000a010c0418047035e096402291171ffa053c06180d500ba002c00483750191017604b80d701ba053c0538083071e1d6c1c5868307ca15e422c903d00ba4a1a06acf310362067410e831301aa0dd47dd894901be097a093c03315d9030e0419117047d025e053814f012e0474061812386ea06b40c9835f049d030e04180c3012d00e601c803d035d025e0228083222e3ff4053809702ce419411185af01be076204bc127014e01140918033007a025c3f641238306020c0914127829e029c4e58083119202fa002c083222e053c0538741030e0504187831d05ae2a7c53e8ac1000a2b32013c43d004d03d6415862d1045021e07c80a50462160434d80870c8e1f7a072c195184903465fe8bff075e2fe204bc0d1012e27840a58157075a35aa04bc0d1012e27840a68c0f07563022068c21501a234e41d68d3c81b7186c0b5868281a308540f283c51a6902fe0a780bf0106029c1ba8141018701441c540bf9f1207aa05bc1f504660efc1e28d72813f071c1e282368097047c0c2905b1656139c01c804a813b30941d58c1e812f314462783ab18a901be08e80ee80c736fc1d08dc0809f3874308401980c60064027824b012e3e7c05688c900723fec037809d01dd01be037804f0032027c76a83b11ded027e03780190786088204ec67900c5025e027806f012e0eb41d880831ded025e0378019009e3b541e18083044101be00c804f00c631b463c83a9044201bc33c8c9680df0064636804f18f20ea41108063049601bc01c8083119101be356806f015a013c7fd80ee80df0064027824b00c631b463c83a90442020c7cf4063809e00640318c6d18f20eac645406380c60f141d68ee680c73bec1d98ed4809f0064027806300dd010e02480d7031a444c01e845307e20f941f681fb0a86010c06d8161086101be6f383b31c05018e00c8063040a029c0318019040a0374104804f0fda01c4037867f0b5e339c413406f8cfe3ff2036c09d0ff1018e03685650106018a036cdfb009e0ec400c8de680c704241c4404f803231b40278205041e3214031867b0cea19a464b8c951c1a01b430b858508d2445c4648c31007a1574600843b057e18bc3d685ff0f6a1914649406d9c1a087c234886080c7013c00c8205041e042401f812e809f0064636814f039d010e01e80db0f16046a00ccae500320dfc0218207009e063406e80d700c62834084814f0386044a031c3bf1c05013e02180190432086a021c01923fe010c0a7804f18f20ef477b40438c12010a027c37f040205b2021d1ff0336010c07080ad03b9010e0a791fe8033025c021806d00c640cc04f80b71cc600641018e8c803340cc7318ae500de05c47c490171b12383402787290e5a3e2c37e80bf08ce066c23b81730ab20fac88b8d4919d238fc82380190a9a14fc0df839b056214f205fc06f202e38348198e631f123624027872f0dd6)) (q (ReplayFast.packedGroup 6 0x3e03884ab078e20ac2d78d26801b060c6a280f50b5e350434083b31f4634da001c00300170014000818303dd000e00281090006002c0068f9307fa038a006c0070212002c4308003000a000408e800d023e060c070400d8fda129400781aa8017000c0028001023a04240c181c300160034007c569032d0036002800301ca002e0c18001023a070c0e580070f9a00240849033001e002c00683650c1604ec7d1927f0736048402f82cf13020b1404086db02c62a5400e400d8012000408e8187000e06c452e8fb1186a1cd4127808f0922046c057400b8002047489792d321210026188805480070014000811d0006042430480e1021e047c7cf800b002203c42c686050bfe000408e85ab0b5e002400640118002441c88281b0801b001c04092730286008c4a4400b800a001c3f6886123fe12942d780810355000e0008109000a21741ad806706f20c4452c8597016a04740c380070fda0384087811f01fa16d40ef8bfd17ce12ac079803680030004001801319be04240364001800a00040088013001617fc048815e801700140714009833600142ff80910b561694939803a800300040c28011002604240038039045e04441c680350a820024005844b001a066c0d380171f5a074a00bc31106120424062816f030a05a42738ad7052900360088001000e04243f68009007242b400d400b807204340d7813f015d0026084822f009206348898445009500060088109000216fc3ea82590136002c00485b70419000600381091f1a004400987ed002e0064006838b071a047c04185410036066c08681c50d5a0004108806502322b2405a89eb103d006e43083fd094a2e1a006c011000a002601e8009001a001c09e80ae8033042400386091f3e00fc8568083038a06d200bc5af0026004400381091f1a1fb42f5823903a200140ca8df902a63092008c007010200142d78011002e006c03d80570031006e0038081000a16bc0088017205a00660c8802c802f004c003841d0206005c13b87ed10c21294094801900f645f401889cb195a35844528d828033015c0824017800e04243f681330066006403d886100ae129437f40118022001c04085af03060014009841d0206042413f81971f1a0f6481b826f0035004600380810b5e060c0028013083a040c1368109002e004448d89150d6237b41ca802100322182008c007010216bc0c1800500261074136810910ba207440b801106a2140c7db87c50fa61a7c34e85dd0c7e0a4c1138688802f03140038081048600d41a382f903821a9c11a825080272054135886502122174001826b002e004c003801f0fd9005e00b886a803f1ac4002818304c2380425288608027004c0398814802f105428388448027005c0658109000e294c528808519ee007c64e894b04fe3e1c00983bf19f9007e528810914a6021467b885d07be33fc30280050215005e00b80cb000e04243f6801f10c212940028cfa803f33e400c8bed03720ec418b8f9e803315a40b98076802f005c0658109000e327467c8cf704fe0e9c5f640178196042442e8cf707be05643028cfe8027276c4ee8109010a0e6c1cc8f8717de15145f9808b0776079c5f8400f8a8e3d040a24007800a004c430800f002e042400390ad00163e7c0ea8009018e18147c6911104de0034857803f002647fc00c814702f619a409c40198b5e17fc8bd801918262522003c0170b5e00ac009800f000e042403f801723fe17fc302885d003e3d4c012401f801e042442e802b0026001c03f8027002e17fc30281d5043a0d7c15781f11ebe27ac00f883a804f005c2d780290056009c009808d001e005c8ff86090212216c01781d704ba36d2017c0270026003c00b91ff0c0a2524137807503e207344088073031d00ae009801723fe057a014c013001e005c8ff8007021201fc0af4027811a3ff200bc0130306009c00b86890d161a8403482c2802f009c009818305fe005c16180bd0452216c3588864802f009c009800f10c2060c08483fd002e00a4050838a80531a047c6830105f6002401e8f81072a00a4017802b078e3b8c7188d371caa15442ed80ce805730bc068802b18dd00be69c8e331dd200ae15f88228053039c015401787fa3e340a4865f20c215bc2b89097071a078c00b92830e46076c06c844f00520ecc1d78562805303640148c691a6e336c6bb821701a500a60e483c708da3022013c08d0306003c084868b004e00cc8cb402780263e4c0cb402184f2011200cc5910b4e05e2009c19b0306070c0cd8183045603340aa8161004215a47cf8f8d0ae23ecc1c583892552004c345868122f6002429f801903e60b8c17d863f004e05dc09a802901ee02e2014c6930d6207fc41740218052060c0b081cb004200bc0be402182c2008401482c3030604dc0204029804205840148393032d011613a8ec6804309cc0c18161033616bc2d285ab0c0a17fc8bd804720f2023413d810f004203c4939813112c2196c01d80230062252416e804504ad011e0cd8183045605840238669015203c2023c16104b609cc8bd85ff0c0a16ac2d285af02c201148fc854b049a05f4176817e808b2dc442d4043830616bc3448fa305863e3411f404187363e8c2a3853f02420bec08b402f85f6066c1158161038606040cc81070ca603aa013c869104e02ac4294025872a) (ReplayFast.packedGroup 2 0x183002a001408480010006002408e80070fda01c403587cd03062ed40e1800b0176314c0218827105e0254026400b80e20be4412400980020474004800b000e04243f6800300e201ac0c381830386043c07e80fb0b6a02bc007800d0cea15c46a083bf1a65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26741 : (runProg 6 (evenMask 217) (s26741,get4 s26741 0) p26741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h39 h46 h62 h72 h80 h88 h91 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4001 u8 8) u27 27) u72 72) u91 91)
  have u81 := (R (R (R (R Z4002 u8 8) u27 27) u72 72) u91 91)
  have u33 := (R (R (R (R Z4003 u8 8) u27 27) u72 72) u91 91)
  have u97 := (R (R (R (R Z4004 u8 8) u27 27) u72 72) u91 91)
  have u36 := (R (R (R (R (R Z4839 u8 8) u27 27) u72 72) u91 91) u100 100)
  have good : Claims4 f s26741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4755 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z994,Z5998,Z994,Z994⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,⟨(R u120 Z2874 120),(R (R Z7473 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4909 u27 27) u91 91),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1167,Z6178,Z1167,Z1167⟩,⟨Z2229,Z6862,Z2229,Z2229⟩,⟨(R u124 Z3099 124),(R Z7659 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z492,Z5147,Z492,Z492⟩,⟨(R u124 Z1459 124),Z6362,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2395 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,Z7816,Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5474,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u36 Z1723 36),Z6538,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2586 49),Z7376,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4785 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R (R Z6042 u16 16) u80 80),Z1017,Z1017⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z6785 u16 16) u80 80),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u113 Z2934 113),Z7498,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z281,Z4945,Z281,Z281⟩,⟨Z1212,(R (R Z6236 u16 16) u80 80),Z1212,Z1212⟩,⟨(R u36 Z2247 36),Z6892,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3237 u61 61),Z7706,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z510,Z5226,Z510,Z510⟩,⟨(R u93 Z1496 93),Z6406,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z7192 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,Z3493⟩,⟨⟨Z724,(R (R Z5589 u27 27) u91 91),Z724,Z724⟩,⟨(R u36 Z1819 36),Z6576,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2644 36),(R (R Z7410 u16 16) u80 80),(R u36 Z2644 36),(R u36 Z2644 36)⟩,Z3813⟩⟩,⟨⟨⟨Z88,(R (R Z4813 u8 8) u72 72),Z88,Z88⟩,⟨(R u29 Z1044 29),Z6082,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2159 u46 46),Z6817,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3011,Z7554,Z3011,Z3011⟩⟩,⟨⟨Z340,(R (R Z4996 u27 27) u91 91),Z340,Z340⟩,⟨Z1328,(R (R Z6294 u16 16) u80 80),Z1328,Z1328⟩,⟨(R u124 Z2284 124),(R (R Z6945 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u120 Z3299 120),Z7747,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z561 u91 91),Z5302,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1529 93),Z6444,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z7272,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3550⟩,⟨⟨Z920,(R (R Z5697 u27 27) u91 91),Z920,Z920⟩,⟨(R u36 Z1835 36),Z6618,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 Z2742 62),(R (R Z7435 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4843 u8 8) u27 27) u72 72) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1120,Z6128,Z1120,Z1120⟩,⟨Z2186,Z6845,Z2186,Z2186⟩,⟨(R u124 Z3083 124),Z7617,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z455,Z5066,Z455,Z455⟩,⟨Z1359,(R (R Z6326 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z7015,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,Z7777,Z3337,Z3337⟩⟩,⟨⟨(R Z591 u16 16),Z5398,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1594 93),(R Z6482 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z7313,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩,⟨⟨(R Z959 u17 17),Z5964,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1945 u46 46),Z6692,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u39 Z2804 39),(R (R Z7453 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z6006,Z998,Z998⟩,⟨(R u39 Z1989 39),Z6770,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2883 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4922,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z6192,Z1190,Z1190⟩,⟨Z2233,Z6868,Z2233,Z2233⟩,⟨(R u124 Z3103 124),(R Z7671 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z498,Z5182,Z498,Z498⟩,⟨(R u93 Z1484 93),Z6376,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z7130,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,Z7823,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5509 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6546,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u49 Z2591 49),Z7383,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4790 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,Z6052,Z1024,Z1024⟩,⟨(R u109 Z2116 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2953 62),(R Z7506 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z291,Z4955,Z291,Z291⟩,⟨(R u93 Z1286 93),Z6254,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2255,(R (R Z6917 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3261,Z7733,Z3261,Z3261⟩⟩,⟨⟨Z519,Z5246,Z519,Z519⟩,⟨(R u29 Z1501 29),Z6414,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2478,(R (R Z7197 u16 16) u80 80),Z2478,Z2478⟩,Z3500⟩,⟨⟨Z768,Z5619,Z768,Z768⟩,⟨(R u36 Z1823 36),Z6586,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u124 Z2663 124),(R (R Z7416 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4819 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z6096,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2170,(R Z6822 u88 88),Z2170,Z2170⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z7572 u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5006,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1342,Z1342⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6961,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u124 Z3309 124),Z7754,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z565,Z5316,Z565,Z565⟩,⟨(R Z1552 u126 126),(R Z6454 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2515 113),Z7278,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨Z924,Z5732,Z924,Z924⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6625,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 Z2754 62),(R (R Z7439 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3875⟩⟩,⟨⟨⟨Z139,(R (R Z4852 u8 8) u72 72),Z139,Z139⟩,⟨Z1140,Z6138,Z1140,Z1140⟩,⟨Z2197,Z6849,Z2197,Z2197⟩,⟨(R u124 Z3087 124),Z7629,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z466,Z5081,Z466,Z466⟩,⟨Z1427,(R (R Z6334 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u109 Z2356 109),Z7022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3355,Z7784,Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z5419 u27 27) u91 91),Z599,Z599⟩,⟨Z1624,Z6496,Z1624,Z1624⟩,⟨(R u113 Z2553 113),(R Z7341 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨Z969,Z5974,Z969,Z969⟩,⟨Z1956,(R (R Z6716 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u120 Z2817 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4770 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z6016,Z1002,Z1002⟩,⟨(R u39 Z2001 39),Z6774,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7485 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z244,Z4926,Z244,Z244⟩,⟨(R Z1196 u88 88),Z6202,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2238,Z6873,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7684 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z502,Z5209,Z502,Z502⟩,⟨(R u93 Z1488 93),Z6384,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z7144,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,Z7831,Z3462,Z3462⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5526 u27 27) u91 91),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1763 u97 97),Z6556,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2605 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4799 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z6066,Z1031,Z1031⟩,⟨(R Z2133 u97 97),Z6801,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z2975 124),Z7532,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z295 u72 72),Z4968,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z6262,Z1307,Z1307⟩,⟨Z2269,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2269,Z2269⟩,⟨(R u62 Z3268 62),Z7738,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z542,(R (R Z5252 u27 27) u91 91),Z542,Z542⟩,⟨(R u29 Z1505 29),Z6424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z7240,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3506⟩,⟨⟨(R Z774 u80 80),(R (R Z5657 u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u36 Z1827 36),Z6596,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2681,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2681,Z2681⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z4826 u8 8) u27 27) u72 72) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z6110 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2176,Z6831,Z2176,Z2176⟩,⟨(R u124 Z3031 124),Z7587,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z406,Z5041,Z406,Z406⟩,⟨Z1350,(R (R Z6310 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z6975 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,Z7769,Z3319,Z3319⟩⟩,⟨⟨Z573,(R (R Z5340 u27 27) u91 91),Z573,Z573⟩,⟨(R u29 Z1557 29),(R Z6462 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R Z931 u81 81),Z5742,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u109 Z1917 109),Z6640,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R (R Z7445 u16 16) u80 80),Z2770,Z2770⟩,Z3879⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4875 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1145 u88 88),Z6146,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,Z6854,Z2209,Z2209⟩,⟨(R u124 Z3091 124),(R Z7637 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z476,Z5101,Z476,Z476⟩,⟨Z1450,(R (R Z6346 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u109 Z2362 109),Z7059,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z7793,Z3375,Z3375⟩⟩,⟨⟨Z607,Z5434,Z607,Z607⟩,⟨(R Z1632 u16 16),Z6508,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2557 113),Z7351,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩,⟨⟨(R Z985 u81 81),(R Z5982 u88 88),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1963,Z6741,Z1963,Z1963⟩,⟨Z2828,(R (R Z7462 u16 16) u80 80),Z2828,Z2828⟩,(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4775 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z6026,Z1006,Z1006⟩,⟨(R u39 Z2032 39),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),Z7490,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z267,Z4939,Z267,Z267⟩,⟨Z1200,Z6222,Z1200,Z1200⟩,⟨Z2242,Z6880,Z2242,Z2242⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7697,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z506,Z5216,Z506,Z506⟩,⟨(R u93 Z1492 93),Z6396,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u46 46),Z7157,(R Z2456 u46 46),(R Z2456 u46 46)⟩,Z3467⟩,⟨⟨(R Z719 u80 80),Z5541,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6568,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4804 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),Z6074,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2151,Z6809,Z2151,Z2151⟩,⟨(R u124 Z2988 124),Z7547,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4980,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1321,Z6278,Z1321,Z1321⟩,⟨Z2275,(R (R Z6940 u16 16) u80 80),Z2275,Z2275⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7743,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z551,Z5262,Z551,Z551⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6434,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2495 49),Z7259,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3542⟩,⟨⟨(R Z904 u17 17),(R (R Z5674 u27 27) u91 91),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u36 Z1831 36),Z6608,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2719 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4837 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z6120,Z1108,Z1108⟩,⟨Z2182,Z6840,Z2182,Z2182⟩,⟨(R Z3051 u91 91),Z7604,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u65 Z440 65),Z5059,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R (R Z6318 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2320 109),Z6996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z7773,Z3327,Z3327⟩⟩,⟨⟨Z580,(R (R Z5357 u27 27) u91 91),Z580,Z580⟩,⟨(R u93 Z1581 93),(R Z6472 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨Z936,Z5956,Z936,Z936⟩,⟨Z1936,Z6658,Z1936,Z1936⟩,⟨Z2779,(R (R Z7449 u16 16) u80 80),Z2779,Z2779⟩,Z3884⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4904,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1151,Z6164,Z1151,Z1151⟩,⟨Z2219,Z6858,Z2219,Z2219⟩,⟨(R u124 Z3095 124),(R Z7651 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z486,(R (R Z5129 u27 27) u91 91),Z486,Z486⟩,⟨(R u124 Z1454 124),(R Z6354 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7073 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3422,Z7802,Z3422,Z3422⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5448 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6524,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z7364,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3735⟩,⟨⟨Z990,Z5990,Z990,Z990⟩,⟨Z1969,Z6755,Z1969,Z1969⟩,⟨(R u120 Z2868 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (R Z4751 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4756 u8 8) u27 27) u72 72) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,Z6000,Z995,Z995⟩,⟨(R u39 Z1983 39),Z6763,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2877 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4915,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1169,Z6180,Z1169,Z1169⟩,⟨Z2230,Z6863,Z2230,Z2230⟩,⟨(R u124 Z3100 124),(R Z7666 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z495,Z5159,Z495,Z495⟩,⟨(R Z1460 u91 91),Z6366,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7081 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3451,Z7818,Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5480,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1737 u33 33),Z6540,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2588 49),Z7377,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4786 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z6046,Z1018,Z1018⟩,⟨Z2083,(R (R Z6786 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2942,Z7500,Z2942,Z2942⟩⟩,⟨⟨Z282,Z4946,Z282,Z282⟩,⟨(R (R Z1224 u8 8) u56 56),Z6244,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2249,Z6894,Z2249,Z2249⟩,⟨Z3258,Z7711,Z3258,Z3258⟩⟩,⟨⟨Z511,Z5234,Z511,Z511⟩,⟨(R u93 Z1497 93),Z6408,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2466,(R (R Z7193 u16 16) u80 80),Z2466,Z2466⟩,Z3495⟩,⟨⟨(R Z747 u16 16),(R (R Z5592 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u36 Z1820 36),Z6578,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4814 u8 8) u27 27) u72 72) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z6084,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2162 u46 46),(R Z6818 u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3016,Z7556,Z3016,Z3016⟩⟩,⟨⟨Z343,(R (R Z5001 u27 27) u91 91),Z343,Z343⟩,⟨Z1335,(R (R Z6296 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u124 Z2287 124),Z6946,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3300,Z7748,Z3300,Z3300⟩⟩,⟨⟨(R Z562 u91 91),Z5313,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1531 93),Z6448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z7273,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩,⟨⟨Z921,Z5718,Z921,Z921⟩,⟨(R u36 Z1836 36),Z6620,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 Z2743 62),(R (R Z7436 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4844 u8 8) u27 27) u72 72) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z6130,Z1127,Z1127⟩,⟨Z2187,Z6846,Z2187,Z2187⟩,⟨(R u124 Z3084 124),Z7618,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z459,Z5072,Z459,Z459⟩,⟨Z1413,(R (R Z6328 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z7016,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7779,Z3339,Z3339⟩⟩,⟨⟨Z593,Z5403,Z593,Z593⟩,⟨(R u93 Z1595 93),(R Z6486 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z7318,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩,⟨⟨(R (R Z960 u17 17) u27 27),Z5966,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R Z1948 u46 46),Z6696,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u39 Z2806 39),(R (R Z7454 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4767 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z6008,Z999,Z999⟩,⟨(R u39 Z1993 39),Z6771,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7478 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4923,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,Z6194,Z1192,Z1192⟩,⟨Z2235,Z6869,Z2235,Z2235⟩,⟨(R u124 Z3104 124),(R Z7672 u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z499,(R (R Z5196 u27 27) u91 91),Z499,Z499⟩,⟨(R u93 Z1485 93),Z6378,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z7136,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3456,Z7824,Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5512,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1760 u97 97) u100 100),Z6548,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2602 113),Z7386,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4792 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z6056 u88 88),Z1025,Z1025⟩,⟨(R u109 Z2121 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2963 62),(R Z7511 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z292,Z4960,Z292,Z292⟩,⟨(R u93 Z1287 93),Z6256,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u36 Z2257 36),Z6922,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3263,Z7734,Z3263,Z3263⟩⟩,⟨⟨Z525,(R (R Z5247 u27 27) u91 91),Z525,Z525⟩,⟨(R u29 Z1502 29),Z6416,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2482,(R (R Z7200 u16 16) u80 80),Z2482,Z2482⟩,Z3501⟩,⟨⟨(R Z771 u80 80),Z5624,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u36 Z1824 36),Z6588,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7417 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4820 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z6102,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2171,(R Z6828 u88 88),Z2171,Z2171⟩,⟨(R u124 Z3026 124),(R Z7577 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5007,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1344,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z6962,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3310 120),Z7758,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z567,Z5318,Z567,Z567⟩,⟨Z1553,(R Z6456 u88 88),Z1553,Z1553⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7291,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3582⟩,⟨⟨Z926,Z5733,Z926,Z926⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6630,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2757 u56 56),(R (R Z7442 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨Z141,(R (R Z4858 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1142 u88 88),Z6140,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,Z6850,Z2198,Z2198⟩,⟨(R u124 Z3088 124),(R Z7633 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z471,Z5089,Z471,Z471⟩,⟨Z1430,(R (R Z6340 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u109 Z2357 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,Z7785,Z3357,Z3357⟩⟩,⟨⟨Z600,Z5422,Z600,Z600⟩,⟨(R Z1629 u16 16),Z6498,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2554 113),Z7344,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3688⟩,⟨⟨Z981,Z5976,Z981,Z981⟩,⟨Z1957,Z6730,Z1957,Z1957⟩,⟨(R u120 Z2818 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4771 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z6020,Z1003,Z1003⟩,⟨(R u39 Z2002 39),Z6778,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7486 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z247,Z4928,Z247,Z247⟩,⟨(R Z1197 u88 88),Z6206,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2239,Z6874,Z2239,Z2239⟩,⟨(R u62 Z3169 62),Z7688,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z503,(R (R Z5210 u27 27) u91 91),Z503,Z503⟩,⟨(R u93 Z1489 93),Z6388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z7151,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,Z7834,Z3463,Z3463⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5527 u27 27) u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1765,Z6560,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4800 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1035,Z6068,Z1035,Z1035⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨(R u124 Z2976 124),Z7533,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4970,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1311,Z6266,Z1311,Z1311⟩,⟨(R u124 Z2271 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3274,Z7739,Z3274,Z3274⟩⟩,⟨⟨Z543,(R (R Z5253 u27 27) u91 91),Z543,Z543⟩,⟨(R u29 Z1506 29),Z6426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2486 u80 80),Z7250,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3528⟩,⟨⟨Z776,(R (R Z5658 u27 27) u91 91),Z776,Z776⟩,⟨(R u36 Z1828 36),Z6602,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2682 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4827 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1099,(R (R Z6112 u16 16) u80 80),Z1099,Z1099⟩,⟨Z2177,Z6832,Z2177,Z2177⟩,⟨(R u124 Z3033 124),Z7596,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u1 Z408 1),Z5046,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,(R (R Z6312 u16 16) u80 80),Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z6992,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,Z7770,Z3320,Z3320⟩⟩,⟨⟨Z574,Z5345,Z574,Z574⟩,⟨(R u29 Z1567 29),(R Z6464 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨(R Z932 u81 81),Z5806,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6644,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2772 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3880⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4884 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1146,Z6148,Z1146,Z1146⟩,⟨Z2210,Z6855,Z2210,Z2210⟩,⟨(R u124 Z3092 124),(R Z7643 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z477,(R (R Z5103 u27 27) u91 91),Z477,Z477⟩,⟨Z1451,(R (R Z6348 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2364 109),Z7061,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,Z7795,Z3385,Z3385⟩⟩,⟨⟨Z611,Z5436,Z611,Z611⟩,⟨(R (R Z1653 u80 80) u88 88),Z6512,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7354,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R Z5984 u88 88),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1966,Z6742,Z1966,Z1966⟩,⟨Z2831,(R (R Z7463 u16 16) u80 80),Z2831,Z2831⟩,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4777 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,Z6030,Z1007,Z1007⟩,⟨(R u39 (R u36 Z2035 36) 39),(R (R Z6782 u16 16) u80 80),(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨(R u113 Z2927 113),Z7492,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4940 u27 27) u91 91),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1202,Z6224,Z1202,Z1202⟩,⟨Z2243,Z6882,Z2243,Z2243⟩,⟨Z3216,Z7698,Z3216,Z3216⟩⟩,⟨⟨Z507,Z5221,Z507,Z507⟩,⟨(R u93 Z1493 93),Z6398,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7173 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3488⟩,⟨⟨(R Z720 u80 80),Z5552,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6570,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4806 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,Z6076,Z1039,Z1039⟩,⟨Z2152,Z6812,Z2152,Z2152⟩,⟨Z2992,Z7550,Z2992,Z2992⟩⟩,⟨⟨Z300,(R (R Z4991 u27 27) u91 91),Z300,Z300⟩,⟨Z1322,Z6280,Z1322,Z1322⟩,⟨(R u124 Z2278 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3296 124),Z7744,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z556,Z5267,Z556,Z556⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6436,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2496 49),Z7264,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3545⟩,⟨⟨(R Z905 u17 17),(R (R Z5679 u27 27) u91 91),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u36 Z1832 36),Z6612,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2720 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4838 u8 8) u27 27) u72 72) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,(R Z6122 u88 88),Z1111,Z1111⟩,⟨Z2183,Z6841,Z2183,Z2183⟩,⟨(R u124 Z3080 124),Z7607,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5061 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z6320 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z7002,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z7774,Z3328,Z3328⟩⟩,⟨⟨Z581,Z5368,Z581,Z581⟩,⟨(R u93 Z1582 93),(R Z6476 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨Z942,Z5958,Z942,Z942⟩,⟨Z1937,Z6660,Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R (R Z7450 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4905,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1154,Z6172,Z1154,Z1154⟩,⟨Z2220,Z6859,Z2220,Z2220⟩,⟨(R u124 Z3096 124),(R Z7653 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z488,(R (R Z5131 u27 27) u91 91),Z488,Z488⟩,⟨(R u124 Z1455 124),(R Z6356 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2385 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3424,Z7803,Z3424,Z3424⟩⟩,⟨⟨Z615,(R (R Z5453 u27 27) u91 91),Z615,Z615⟩,⟨(R (R Z1657 u80 80) u88 88),Z6528,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z7369,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3737⟩,⟨⟨Z991,Z5992,Z991,Z991⟩,⟨Z1971,Z6756,Z1971,Z1971⟩,⟨(R u120 Z2869 120),(R (R Z7469 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z4752 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4757 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,Z6002,Z996,Z996⟩,⟨(R u39 Z1984 39),(R (R Z6764 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2878 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4920,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z6182,Z1172,Z1172⟩,⟨Z2231,Z6864,Z2231,Z2231⟩,⟨(R u124 Z3101 124),(R Z7667 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z496,Z5164,Z496,Z496⟩,⟨(R u29 Z1468 29),Z6368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7106,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3452,Z7821,Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5493,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1755,Z6542,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z7378,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4787 u8 8) u27 27) u72 72) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z6048,Z1019,Z1019⟩,⟨(R u45 Z2084 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z7501 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z283,Z4947,Z283,Z283⟩,⟨(R u29 Z1261 29),(R Z6246 u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u36 Z2251 36),(R (R Z6902 u16 16) u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3259,Z7712,Z3259,Z3259⟩⟩,⟨⟨Z512,(R (R Z5235 u27 27) u91 91),Z512,Z512⟩,⟨(R u93 Z1498 93),Z6410,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2472,(R (R Z7195 u16 16) u80 80),Z2472,Z2472⟩,Z3496⟩,⟨⟨(R Z748 u16 16),(R (R Z5597 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u36 Z1821 36),Z6580,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4815 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z6088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2164,(R Z6819 u88 88),Z2164,Z2164⟩,⟨(R Z3020 u60 60),(R Z7567 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z5003,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1337,(R (R Z6298 u16 16) u80 80),Z1337,Z1337⟩,⟨(R Z2290 u100 100),Z6951,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7749,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z563 u91 91),Z5314,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1532 93),(R Z6450 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z7275,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨Z922,Z5719,Z922,Z922⟩,⟨(R u36 Z1837 36),Z6622,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 Z2751 62),(R (R Z7437 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4848 u8 8) u27 27) u72 72) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1128,Z6134,Z1128,Z1128⟩,⟨Z2188,Z6847,Z2188,Z2188⟩,⟨(R u124 Z3085 124),Z7620,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z460,Z5074,Z460,Z460⟩,⟨Z1424,(R (R Z6330 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 Z2326 109),Z7017,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z7781,Z3351,Z3351⟩⟩,⟨⟨Z594,Z5411,Z594,Z594⟩,⟨(R Z1604 u91 91),(R Z6490 u88 88),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2551 113),(R Z7334 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨(R (R Z962 u17 17) u27 27),(R (R Z5970 u16 16) u80 80),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨Z1951,Z6704,Z1951,Z1951⟩,⟨(R u39 Z2807 39),(R (R Z7455 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4768 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z6012,Z1000,Z1000⟩,⟨(R u39 Z1996 39),Z6772,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7481 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4924,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z6198,Z1193,Z1193⟩,⟨Z2236,Z6871,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7673 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z500,Z5207,Z500,Z500⟩,⟨(R u93 Z1486 93),Z6380,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z7138,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,Z7826,Z3458,Z3458⟩⟩,⟨⟨Z671,(R (R Z5521 u27 27) u91 91),Z671,Z671⟩,⟨(R (R Z1761 u97 97) u100 100),Z6552,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u113 Z2603 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4794 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z6062,Z1029,Z1029⟩,⟨(R u109 Z2122 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2965 62),Z7516,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z293,Z4965,Z293,Z293⟩,⟨(R u93 Z1299 93),Z6258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u36 Z2260 36),Z6925,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3264,Z7735,Z3264,Z3264⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z5249 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1503 29),Z6418,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2483 u80 80),(R Z7203 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3503⟩,⟨⟨(R Z772 u80 80),(R (R Z5654 u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u36 Z1825 36),Z6592,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u124 Z2669 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4821 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z6106,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2173,Z6829,Z2173,Z2173⟩,⟨(R u124 Z3028 124),Z7578,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5011,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,(R (R Z6306 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z6964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z7762,Z3317,Z3317⟩⟩,⟨⟨Z568,Z5321,Z568,Z568⟩,⟨(R u29 Z1555 29),(R Z6458 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R Z7296 u16 16) u80 80),Z2522,Z2522⟩,Z3585⟩,⟨⟨Z927,Z5737,Z927,Z927⟩,⟨(R u109 Z1905 109),Z6632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),(R (R Z7443 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4869 u8 8) u72 72),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1143 u88 88),Z6142,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,Z6851,Z2199,Z2199⟩,⟨(R u124 Z3089 124),(R Z7634 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z472,(R (R Z5090 u27 27) u91 91),Z472,Z472⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z6342 u16 16) u80 80),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2359 109),Z7054,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3372,Z7786,Z3372,Z3372⟩⟩,⟨⟨Z605,(R (R Z5431 u27 27) u91 91),Z605,Z605⟩,⟨(R Z1630 u16 16),Z6500,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2555 113),Z7345,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨(R (R Z983 u81 81) u91 91),Z5978,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1961,(R (R Z6733 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u120 Z2820 120),(R (R Z7460 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R (R (R (R Z4739 u8 8) u27 27) u72 72) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z4772 u8 8) u27 27) u72 72) u91 91),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1004,Z6022,Z1004,Z1004⟩,⟨Z2030,(R (R Z6779 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2893,(R (R Z7488 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z255,Z4930,Z255,Z255⟩,⟨(R Z1198 u88 88),Z6208,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2240,Z6875,Z2240,Z2240⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),Z7689,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z504,Z5211,Z504,Z504⟩,⟨(R u93 Z1490 93),Z6390,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z7153,Z2435,Z2435⟩,⟨Z3464,Z7847,Z3464,Z3464⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5531 u27 27) u91 91),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6562,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u113 Z2613 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4801 u8 8) u27 27) u72 72) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),Z6070,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2146,Z6805,Z2146,Z2146⟩,⟨(R u124 Z2986 124),Z7537,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4978,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1316,Z6270,Z1316,Z1316⟩,⟨Z2272,(R (R Z6937 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u62 Z3280 62),Z7740,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z545,(R (R Z5257 u27 27) u91 91),Z545,Z545⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6428,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2487 u80 80),Z7257,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3531⟩,⟨⟨Z883,(R (R Z5662 u27 27) u91 91),Z883,Z883⟩,⟨(R u36 Z1829 36),Z6604,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2708 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4829 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z6114,Z1105,Z1105⟩,⟨Z2179,Z6833,Z2179,Z2179⟩,⟨Z3037,Z7598,Z3037,Z3037⟩⟩,⟨⟨(R u1 Z420 1),Z5057,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,(R (R Z6314 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6994,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z7771,Z3323,Z3323⟩⟩,⟨⟨Z575,(R (R Z5352 u27 27) u91 91),Z575,Z575⟩,⟨(R u29 Z1568 29),(R Z6468 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩,⟨⟨(R Z933 u81 81),Z5856,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1924,Z6648,Z1924,Z1924⟩,⟨(R u120 Z2773 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3881⟩⟩,⟨⟨⟨Z175,(R (R Z4888 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1147 u88 88),Z6154,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨(R u124 Z3093 124),(R Z7645 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z478,(R (R Z5115 u27 27) u91 91),Z478,Z478⟩,⟨(R u124 Z1452 124),Z6350,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,Z7066,Z2382,Z2382⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5443 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1654 u88 88),Z6518,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,Z7356,Z2574,Z2574⟩,Z3729⟩,⟨⟨(R (R Z988 u81 81) u91 91),Z5986,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1967,Z6747,Z1967,Z1967⟩,⟨(R Z2839 u103 103),(R (R Z7466 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4783 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,Z6034,Z1008,Z1008⟩,⟨(R u36 Z2041 36),(R (R Z6783 u16 16) u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2928 113),Z7495,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4941,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1203,Z6228,Z1203,Z1203⟩,⟨(R u36 Z2244 36),(R (R Z6886 u16 16) u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3234 u61 61),Z7699,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z508,Z5222,Z508,Z508⟩,⟨(R u93 Z1494 93),(R Z6402 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u46 46),Z7180,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3489⟩,⟨⟨(R Z721 u80 80),Z5558,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6572,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4808 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),Z6078,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2156,Z6813,Z2156,Z2156⟩,⟨(R Z2997 u126 126),Z7551,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4993 u27 27) u91 91),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1323,Z6284,Z1323,Z1323⟩,⟨(R u124 Z2280 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3297 124),Z7745,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z559 u91 91),Z5284,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1527 93),Z6438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7266,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3546⟩,⟨⟨(R Z906 u17 17),(R (R Z5687 u27 27) u91 91),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u36 Z1833 36),Z6614,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2731,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2731,Z2731⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4840 u8 8) u27 27) u72 72) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R Z6124 u88 88),Z1114,Z1114⟩,⟨Z2184,Z6842,Z2184,Z2184⟩,⟨(R u124 Z3081 124),Z7611,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u65 Z446 65),Z5062,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z6322 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z7004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,Z7775,Z3331,Z3331⟩⟩,⟨⟨Z585,Z5372,Z585,Z585⟩,⟨(R u93 Z1583 93),(R Z6478 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z5960,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨Z1940,Z6676,Z1940,Z1940⟩,⟨Z2787,(R (R Z7451 u16 16) u80 80),Z2787,Z2787⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4906,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1155,(R (R Z6174 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2223,Z6860,Z2223,Z2223⟩,⟨(R u124 Z3097 124),(R Z7654 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z489,(R (R Z5132 u27 27) u91 91),Z489,Z489⟩,⟨(R u124 Z1457 124),Z6358,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2386 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3427,Z7807,Z3427,Z3427⟩⟩,⟨⟨(R Z616 u80 80),Z5458,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6534,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7371,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩,⟨⟨Z992,Z5994,Z992,Z992⟩,⟨Z1972,Z6757,Z1972,Z1972⟩,⟨(R u120 Z2871 120),(R (R Z7470 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4759 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z997,Z6004,Z997,Z997⟩,⟨(R u39 Z1987 39),Z6769,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2880 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4921,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1186,Z6184,Z1186,Z1186⟩,⟨Z2232,Z6867,Z2232,Z2232⟩,⟨(R u124 Z3102 124),(R Z7668 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z497,Z5177,Z497,Z497⟩,⟨(R (R u29 Z1483 29) u61 61),Z6374,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2398 45),(R Z7117 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3454,Z7822,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5498,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1756,Z6544,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z7382,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4788 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z6050,Z1023,Z1023⟩,⟨(R u109 Z2110 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2952 62),(R Z7505 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z290,(R (R Z4954 u27 27) u91 91),Z290,Z290⟩,⟨(R (R Z1278 u17 17) u27 27),Z6252,(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,⟨(R u36 Z2253 36),(R Z6905 u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3260,Z7716,Z3260,Z3260⟩⟩,⟨⟨Z513,Z5238,Z513,Z513⟩,⟨(R u93 Z1499 93),Z6412,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2475,(R (R Z7196 u16 16) u80 80),Z2475,Z2475⟩,Z3498⟩,⟨⟨Z750,Z5618,Z750,Z750⟩,⟨(R u36 Z1822 36),Z6584,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u120 Z2661 120),(R (R Z7414 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4817 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z6090,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2166,(R Z6820 u88 88),Z2166,Z2166⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7571 u88 88),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5005,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R (R Z6300 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z6952,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7753,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z5315 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1534 93),(R Z6452 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z7277,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨Z923,Z5724,Z923,Z923⟩,⟨(R u36 Z1838 36),Z6624,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 Z2752 62),(R (R Z7438 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4850 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z6136,Z1139,Z1139⟩,⟨Z2189,Z6848,Z2189,Z2189⟩,⟨(R u124 Z3086 124),Z7622,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z465,Z5075,Z465,Z465⟩,⟨Z1425,(R (R Z6332 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z7021,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,Z7782,Z3352,Z3352⟩⟩,⟨⟨Z595,Z5418,Z595,Z595⟩,⟨Z1606,Z6494,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R Z7336 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩,⟨⟨Z968,(R (R Z5972 u16 16) u80 80),Z968,Z968⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨(R u120 Z2815 120),(R (R Z7456 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4769 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,Z6014,Z1001,Z1001⟩,⟨(R u39 Z1999 39),Z6773,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7484 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4925 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z6200,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2237,Z6872,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7677 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z501,Z5208,Z501,Z501⟩,⟨(R u93 Z1487 93),Z6382,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z7143,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,Z7829,Z3460,Z3460⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5523 u27 27) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6554,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2604 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4798 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,Z6064,Z1030,Z1030⟩,⟨(R u109 Z2128 109),Z6797,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),Z7530,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4967 u27 27) u91 91),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1304 u81 81) u91 91),Z6260,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R Z2265 u60 60),(R (R Z6932 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u62 Z3267 62),Z7736,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z539,(R (R Z5251 u27 27) u91 91),Z539,Z539⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6420,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2484 u80 80),(R Z7233 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3505⟩,⟨⟨(R Z773 u80 80),(R (R Z5656 u27 27) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u36 Z1826 36),Z6594,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7422 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4825 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1091 u81 81),Z6108,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2175,Z6830,Z2175,Z2175⟩,⟨(R u124 Z3030 124),Z7582,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z352 u103 103),Z5023,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R (R Z6308 u16 16) u80 80),Z1348,Z1348⟩,⟨(R u109 Z2315 109),Z6966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z7765,Z3318,Z3318⟩⟩,⟨⟨Z569,(R (R Z5328 u27 27) u91 91),Z569,Z569⟩,⟨(R u29 Z1556 29),(R Z6460 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨(R Z930 u81 81),Z5738,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u109 Z1906 109),Z6636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4871 u8 8) u72 72),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1144 u88 88),Z6144,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2205,Z6853,Z2205,Z2205⟩,⟨(R u124 Z3090 124),(R Z7636 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z475,Z5093,Z475,Z475⟩,⟨(R Z1439 u60 60),(R (R Z6344 u16 16) u80 80),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2360 109),Z7057,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,Z7790,Z3373,Z3373⟩⟩,⟨⟨Z606,Z5432,Z606,Z606⟩,⟨(R Z1631 u16 16),Z6502,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2556 113),Z7346,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨(R (R Z984 u81 81) u91 91),Z5980,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z1962,Z6738,Z1962,Z1962⟩,⟨(R u120 Z2822 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4773 u8 8) u72 72),Z35,Z35⟩,⟨Z1005,Z6024,Z1005,Z1005⟩,⟨(R u39 (R u36 Z2031 36) 39),(R (R Z6780 u16 16) u80 80),(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,⟨(R u49 Z2895 49),(R Z7489 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z256,Z4936,Z256,Z256⟩,⟨(R Z1199 u88 88),Z6210,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,Z6877,Z2241,Z2241⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),Z7691,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z505,Z5215,Z505,Z505⟩,⟨(R u93 Z1491 93),Z6392,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2452,Z7156,Z2452,Z2452⟩,Z3465⟩,⟨⟨(R Z718 u80 80),Z5533,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6566,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4802 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),Z6072,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2150,Z6808,Z2150,Z2150⟩,⟨(R u124 Z2987 124),Z7538,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z298,(R (R Z4979 u27 27) u91 91),Z298,Z298⟩,⟨Z1317,Z6276,Z1317,Z1317⟩,⟨(R u124 Z2274 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7742,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨Z547,Z5259,Z547,Z547⟩,⟨(R u29 Z1508 29),Z6432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z7258,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3540⟩,⟨⟨Z894,(R (R Z5673 u27 27) u91 91),Z894,Z894⟩,⟨(R u36 Z1830 36),Z6606,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2713 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4831 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z6118,Z1107,Z1107⟩,⟨Z2180,Z6839,Z2180,Z2180⟩,⟨Z3042,Z7599,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z5058,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z6316 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2319 109),Z6995,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7772,Z3325,Z3325⟩⟩,⟨⟨Z579,(R (R Z5354 u27 27) u91 91),Z579,Z579⟩,⟨(R u29 Z1569 29),(R Z6470 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩,⟨⟨(R Z934 u81 81),Z5954,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1934,Z6656,Z1934,Z1934⟩,⟨(R u120 Z2776 120),(R (R Z7448 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3882⟩⟩,⟨⟨⟨Z181,(R (R Z4897 u8 8) u72 72),Z181,Z181⟩,⟨Z1148,Z6156,Z1148,Z1148⟩,⟨Z2217,Z6857,Z2217,Z2217⟩,⟨(R u124 Z3094 124),(R Z7646 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z483,(R (R Z5127 u27 27) u91 91),Z483,Z483⟩,⟨Z1453,Z6352,Z1453,Z1453⟩,⟨(R u45 Z2383 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,Z7798,Z3417,Z3417⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5447 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1655 u80 80),Z6520,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z7363,Z2575,Z2575⟩,Z3733⟩,⟨⟨Z989,Z5988,Z989,Z989⟩,⟨Z1968,(R (R Z6749 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2867 120),(R (R Z7467 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4784 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z6038,Z1009,Z1009⟩,⟨(R u120 Z2070 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),Z7496,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4943,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1206,(R (R Z6234 u16 16) u80 80),Z1206,Z1206⟩,⟨Z2246,Z6891,Z2246,Z2246⟩,⟨(R Z3235 u61 61),Z7703,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z509,(R (R Z5223 u27 27) u91 91),Z509,Z509⟩,⟨(R u93 Z1495 93),(R Z6404 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7191 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3491⟩,⟨⟨Z722,(R (R Z5587 u27 27) u91 91),Z722,Z722⟩,⟨(R (R Z1817 u97 97) u103 103),Z6574,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2628,(R (R Z7409 u16 16) u80 80),Z2628,Z2628⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4812 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),Z6080,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2157 u46 46),Z6815,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4995 u27 27) u91 91),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1327,Z6288,Z1327,Z1327⟩,⟨Z2281,(R (R Z6944 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u120 Z3298 120),Z7746,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z560,Z5297,Z560,Z560⟩,⟨(R u93 Z1528 93),Z6440,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z7267,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3547⟩,⟨⟨(R Z907 u17 17),(R (R Z5692 u27 27) u91 91),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u36 Z1834 36),Z6616,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2734,(R (R Z7434 u16 16) u80 80),Z2734,Z2734⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4842 u8 8) u27 27) u72 72) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,Z6126,Z1117,Z1117⟩,⟨Z2185,Z6843,Z2185,Z2185⟩,⟨(R u124 Z3082 124),Z7613,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z447 65),Z5064,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z6324 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z7008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,Z7776,Z3335,Z3335⟩⟩,⟨⟨(R Z588 u16 16),Z5397,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1593 93),(R Z6480 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z7311,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R (R Z958 u17 17) u27 27),Z5962,(R (R Z958 u17 17) u27 27),(R (R Z958 u17 17) u27 27)⟩,⟨Z1943,Z6680,Z1943,Z1943⟩,⟨(R u39 Z2803 39),(R (R Z7452 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3887⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4907,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1158,(R (R Z6176 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,⟨(R u124 Z3098 124),(R Z7658 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z491,(R (R Z5137 u27 27) u91 91),Z491,Z491⟩,⟨(R u124 Z1458 124),Z6360,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7077 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3430,Z7814,Z3430,Z3430⟩⟩,⟨⟨(R Z617 u80 80),Z5463,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z7372,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩,⟨⟨Z993,Z5996,Z993,Z993⟩,⟨Z1974,Z6758,Z1974,Z1974⟩,⟨(R u120 Z2872 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R (R Z4754 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26741 ok26741)
